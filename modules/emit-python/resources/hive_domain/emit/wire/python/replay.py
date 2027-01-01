"""Holds the generated module core.py beside it to cases.json and names.json:
replay.py <oldest Python the module runs on> <package it will be written to>

Answers one JSON object on stdout:
  {"version": "3.15.3", "replayed": 120}            every row holds
  {"step": "version", "version": "3.8.20"}          this Python is too old
  {"step": "module", "lines": [..]}                 the package is one of Python's own
  {"step": "load", "lines": [..]}                   the module did not load
  {"step": "replay", "failures": 2, "lines": [..]}  rows that do not hold

cases.json is the document of hive-domain.wire.vectors. names.json says what the
module calls things:
  messages    {name: {"class", "fields": [[json, attribute, kind, absent] ..]}}
  enums       {name: {"class", "members": [[json, member, value] ..]}}
  operations  [{"service", "client", "transport", "method", "path", "input", "output"} ..]
  exports     what __all__ holds
  codes       {code: HTTP status}
  inferred    {HTTP status: code}, for an answer that names no code

kind is a word, or {"message" | "enum": name} or {"list" | "map": kind}. absent is
{"zero": json}, "left-out" or "refused".

A row is a case, an enum, an operation, or the exports with the codes. A value a case holds is
built here from the names, by keyword and unchecked, so the module's own reader is
never asked what is right.

A case that is "unwritten" is read, and what was read is not written.
"""

import dataclasses
import importlib.util
import json
import platform
import sys
import traceback
import typing
from pathlib import Path

HERE = Path(__file__).resolve().parent
SHOWN = 20
# A value refused for one of these when read is refused for it when written.
SHARED = {
    "too-small", "too-large", "too-short", "too-long", "not-finite", "not-a-timestamp", "not-unicode",
    "too-deep",
}


def number(digits):
    """An integer of any length: Python refuses to read thousands of digits."""
    return int(digits) if len(digits) <= 1000 else float(digits)


def loads(text):
    return json.loads(text, parse_int=number)


def load(path):
    spec = importlib.util.spec_from_file_location("core", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules["core"] = module
    spec.loader.exec_module(module)
    return module


def same(a, b):
    """Equal and of equal types at every depth: True == 1 == 1.0 is not enough."""
    if type(a) is not type(b):
        return False
    if dataclasses.is_dataclass(a):
        return all(same(getattr(a, f.name), getattr(b, f.name)) for f in dataclasses.fields(a))
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(same(a[key], b[key]) for key in a)
    if isinstance(a, (list, tuple)):
        return len(a) == len(b) and all(map(same, a, b))
    return a == b and repr(a) == repr(b)


def same_json(a, b):
    """The same data, a number compared as a double and with its sign."""
    if isinstance(a, dict) and isinstance(b, dict):
        return a.keys() == b.keys() and all(same_json(a[key], b[key]) for key in a)
    if isinstance(a, list) and isinstance(b, list):
        return len(a) == len(b) and all(map(same_json, a, b))
    if type(a) in (int, float) and type(b) in (int, float):
        return repr(float(a)) == repr(float(b))
    return type(a) is type(b) and a == b


class NoValue(Exception):
    """JSON data that no value of the module can stand for."""


class Builder:
    """Values of the module made from JSON data, unchecked."""

    def __init__(self, core, names):
        self.core = core
        self.names = names

    def message_class(self, name):
        return getattr(self.core, self.names["messages"][name]["class"])

    def message(self, name, data):
        if not isinstance(data, dict):
            return data
        fields = self.names["messages"][name]["fields"]
        if data.keys() - {json_name for json_name, *_ in fields}:
            raise NoValue
        values = {}
        for json_name, attribute, kind, absent in fields:
            if json_name in data:
                if absent == "left-out" and data[json_name] is None:
                    raise NoValue
                if absent in ({"zero": []}, {"zero": {}}) and data[json_name] == absent["zero"]:
                    continue
                values[attribute] = self.value(kind, data[json_name])
            elif absent == "refused":
                values[attribute] = None
            elif absent not in ("left-out", {"zero": []}, {"zero": {}}):
                values[attribute] = self.value(kind, absent["zero"])
        return self.message_class(name)(**values)

    def value(self, kind, data):
        if kind == "int-text" and type(data) in (int, float):
            raise NoValue
        if kind == "int" and type(data) is float and data.is_integer():
            return int(data)
        if kind == "int-text" and isinstance(data, str):
            digits = data.removeprefix("-")
            plain = digits.isascii() and digits.isdigit() and (digits == "0" or digits[0] != "0")
            return int(data) if plain and data != "-0" else data
        if kind == "float" and type(data) is int and abs(data) < 2**1000:
            return float(data)
        if not isinstance(kind, dict):
            return data
        ((what, of),) = kind.items()
        if what == "message":
            return self.message(of, data)
        if what == "enum":
            enum = self.names["enums"][of]
            named = [member for name, member, _ in enum["members"] if name == data]
            return getattr(getattr(self.core, enum["class"]), named[0]) if named else data
        if what == "list" and isinstance(data, list):
            return tuple(self.value(of, item) for item in data)
        if what == "map" and isinstance(data, dict):
            return {key: self.value(of, item) for key, item in data.items()}
        return data

    def attributes(self, kind, path):
        """The path of the JSON, with the attributes in place of the JSON names."""
        if not path:
            return ()
        step, *rest = path
        ((what, of),) = kind.items()
        if what != "message":
            return (step, *self.attributes(of, rest))
        fields = self.names["messages"][of]["fields"]
        ((attribute, inner),) = [(a, k) for json_name, a, k, _ in fields if json_name == step]
        return (attribute, *self.attributes(inner, rest))

    def kind_at(self, kind, path):
        """The kind of what stands at the path of the JSON."""
        if not path:
            return kind
        step, *rest = path
        ((what, of),) = kind.items()
        if what != "message":
            return self.kind_at(of, rest)
        (inner,) = [k for json_name, _, k, _ in self.names["messages"][of]["fields"] if json_name == step]
        return self.kind_at(inner, rest)

    def is_shared(self, name, problem):
        """True when a value refused so when read is refused so when written. An
        integer of 64 bits and an enum are texts in JSON alone."""
        if problem["reason"] != "not-unicode":
            return problem["reason"] in SHARED
        kind = self.kind_at({"message": name}, problem["path"])
        return kind != "int-text" and "enum" not in kind


def read_and_written(core, builder, case):
    """What is wrong with how the module answers a case that is right."""
    message = builder.message_class(case["type"])
    expected = builder.message(case["type"], json.loads(case["json"]))
    value = core.decode(message, case["text"])
    if not same(value, expected):
        return f"decode answers {value!r}, the value is {expected!r}"
    if core.check(value) is not None:
        return f"check answers {core.check(value)!r}"
    text = core.encode(value)
    if not isinstance(text, str) or not same_json(json.loads(text), json.loads(case["json"])):
        return f"encode answers {text!r}"
    if not same_json(core.to_json(value), json.loads(text)):
        return f"to_json answers {core.to_json(value)!r}"
    return None


def refused(core, builder, case):
    """What is wrong with how the module answers a case that is wrong."""
    message, problem = builder.message_class(case["type"]), case["problem"]
    expected = core.Problem(tuple(problem["path"]), problem["reason"])
    answer = core.decode(message, case["text"])
    if not same(answer, expected):
        return f"decode answers {answer!r}, not {expected!r}"
    if problem["reason"] == "not-json":
        return None
    try:
        value = builder.message(case["type"], loads(case["text"]))
    except (NoValue, RecursionError):
        return None
    if type(value) is not message:
        return None
    written = core.to_json(value)
    if not isinstance(written, core.Problem):
        return f"to_json writes {value!r}, which cannot be read"
    if not same(core.encode(value), written) or not same(core.check(value), written):
        return f"encode and check answer another problem than {written!r}"
    if builder.is_shared(case["type"], problem):
        path = builder.attributes({"message": case["type"]}, problem["path"])
        if not same(written, core.Problem(path, problem["reason"])):
            return f"to_json answers {written!r}, not {problem['reason']} at {path!r}"
    return None


def unwritten(core, builder, case):
    """What is wrong with how the module answers a case that is read and not written."""
    problem = core.Problem(tuple(case["unwritten"]["path"]), case["unwritten"]["reason"])
    expected = builder.message(case["type"], loads(case["text"]))
    value = core.decode(builder.message_class(case["type"]), case["text"])
    if not same(value, expected):
        return f"decode answers {value!r}, the value is {expected!r}"
    for answer in (core.to_json(value), core.encode(value), core.check(value)):
        if not same(answer, problem):
            return f"what was read is answered {answer!r}, not {problem!r}"
    return None


def case_row(core, builder, case):
    if "unwritten" in case:
        return unwritten(core, builder, case)
    judge = read_and_written if "json" in case else refused
    return judge(core, builder, case)


def enum_row(core, enum):
    members = [(member.name, member.value) for member in getattr(core, enum["class"])]
    expected = [(member, value) for _, member, value in enum["members"]]
    return None if members == expected else f"the members are {members!r}, not {expected!r}"


def exports_row(core, names):
    exports, codes = names["exports"], sorted(names["codes"])
    if sorted(typing.get_args(core.Code)) != codes:
        return f"Code is {core.Code!r}, not one of {codes!r}"
    if core.__all__ != exports:
        return f"__all__ is {core.__all__!r}, not {exports!r}"
    absent = [name for name in exports if not hasattr(core, name)]
    return f"no {absent!r} in the module" if absent else None


class Service:
    """A service whose one operation answers what it is told to. Its own names
    start with an underscore, which no operation's does."""

    def __init__(self, methods, asked):
        for method in methods:
            setattr(self, method, self._another)
        setattr(self, asked, self._asked)
        self._answer = None
        self._requests = []

    def _another(self, _request):
        raise AssertionError("another operation was called")

    def _asked(self, request):
        self._requests.append(request)
        return self._answer


class OperationRow:
    """One operation, called through its client and answered by its transport."""

    def __init__(self, core, builder, names, cases, operation):
        siblings = [o["method"] for o in names["operations"] if o["service"] == operation["service"]]
        self.core, self.names, self.operation = core, names, operation
        self.service = Service(siblings, operation["method"])
        self.serve = getattr(core, operation["transport"])(self.service)
        self.sent = []
        self.request, self.answer = (
            builder.message(name, json.loads(cases[name, "json"]["json"]))
            for name in (operation["input"], operation["output"])
        )
        broken = cases.get((operation["input"], "problem"))
        self.broken = broken and builder.message(operation["input"], json.loads(broken["text"]))

    def call(self, send, request):
        client = getattr(self.core, self.operation["client"])(send)
        return getattr(client, self.operation["method"])(request)

    def through(self, path, text):
        self.sent.append((path, text))
        return self.serve(path, text)

    def rows(self):
        """[what, answer, expected] of all that is asked of the operation."""
        core, path = self.core, self.operation["path"]
        self.service._answer = self.answer
        yield "a call", self.call(self.through, self.request), self.answer
        yield "what the service got", self.service._requests, [self.request]
        yield "what was sent", self.sent, [(path, core.encode(self.request))]
        if self.broken is not None:
            problem = core.to_json(self.broken)
            answer = self.call(self.through, self.broken)
            yield "a bad request", answer, core.Failure("invalid_argument", f"request: {problem}", problem)
            yield "what was sent of it", len(self.sent), 1
        for code, status in self.names["codes"].items():
            self.service._answer = core.Failure(code, "why")
            body = {"code": code, "message": "why"}
            got_status, got_body = self.serve(path, core.encode(self.request))
            yield f"the status of {code}", (got_status, json.loads(got_body)), (status, body)
            yield f"a call that fails: {code}", self.call(self.serve, self.request), core.Failure(code, "why")
        for status in [*map(int, self.names["inferred"]), 418, 500]:
            code = self.names["inferred"].get(str(status), "unknown")
            for body in ("", "<html>", "[]", '{"code":"no_code"}', '{"code":["internal"],"message":1}'):
                answer = self.call(lambda _path, _text, now=(status, body): now, self.request)
                yield f"{status} with {body!r}", answer, core.Failure(code, "")
        unread = self.call(lambda _path, _text: (200, "{"), self.request)
        problem = core.Problem((), "not-json")
        yield "an answer that cannot be read", unread, core.Failure("internal", "answer: not-json", problem)
        for what, (at, text), code in (
            ("a request that cannot be read", (path, "{"), "invalid_argument"),
            ("a path that is none", (path + "/", "{}"), "unimplemented"),
        ):
            status, body = self.serve(at, text)
            yield what, (status, json.loads(body)["code"]), (self.names["codes"][code], code)
        self.service._answer = core.Message()
        status, body = self.serve(path, core.encode(self.request))
        yield "an answer of another type", (status, json.loads(body)["code"]), (500, "internal")


def operation_row(core, builder, names, cases, operation):
    for what, answer, expected in OperationRow(core, builder, names, cases, operation).rows():
        if not same(answer, expected):
            return f"{what}: {answer!r}, not {expected!r}"
    return None


def rows(core, names, cases):
    """[what, judge] of every row."""
    builder = Builder(core, names)
    # The last case of each message that is right, and that is refused both ways.
    samples = {}
    for case in cases:
        if "json" in case:
            samples[case["type"], "json"] = case
        elif "problem" in case and case["problem"]["path"] and builder.is_shared(case["type"], case["problem"]):
            samples[case["type"], "problem"] = case
    yield "exports", lambda: exports_row(core, names)
    for name, enum in names["enums"].items():
        yield name, lambda enum=enum: enum_row(core, enum)
    for case in cases:
        yield (
            f"{case['type']} ({case['note']}) of {case['text'][:200]}",
            lambda case=case: case_row(core, builder, case),
        )
    for operation in names["operations"]:
        yield (
            operation["path"],
            lambda operation=operation: operation_row(core, builder, names, samples, operation),
        )


def failure(what, judge):
    """The line that says how the module missed the row, or None."""
    try:
        wrong = judge()
    except Exception as error:
        return f"{what}: raised {error!r}"
    return None if wrong is None else f"{what}: {wrong}"


def verdict(oldest, package):
    if sys.version_info[:2] < tuple(int(part) for part in oldest.split(".")):
        return {"step": "version", "version": platform.python_version()}
    if package in sys.stdlib_module_names:
        return {"step": "module", "lines": [f"{package} is a module of the standard library"]}
    try:
        core = load(HERE / "core.py")
    except BaseException:
        return {"step": "load", "lines": traceback.format_exc().splitlines()}
    names, cases = (
        json.loads((HERE / name).read_text(encoding="utf-8")) for name in ("names.json", "cases.json")
    )
    answers = [failure(what, judge) for what, judge in rows(core, names, cases["cases"])]
    failures = [line for line in answers if line is not None]
    if failures:
        return {"step": "replay", "failures": len(failures), "lines": failures[:SHOWN]}
    return {"version": platform.python_version(), "replayed": len(answers)}


if __name__ == "__main__":
    print(json.dumps(verdict(*sys.argv[1:])))
