"""Replays the rows of rows.json against the generated module core.py beside it:
replay.py <oldest Python the module runs on> <package it will be written to>

Answers one JSON object on stdout:
  {"version": "3.15.3", "replayed": 120}            every row holds
  {"step": "version", "version": "3.8.20"}          this Python is too old
  {"step": "module", "lines": [..]}                 the package is one of Python's own
  {"step": "load", "lines": [..]}                   the module did not load
  {"step": "replay", "failures": 2, "lines": [..]}  rows that do not hold

A row is [target, args, expected]:
  target "a.b", args [..]        the function a.b of the module answers expected
  target "a", args null          the value a of the module is expected
  target ["a", ..], args         the answers of these functions, in order, are expected
  target {"ask": "x"}, args      the function x of ASKED answers expected

A value is JSON, and an object in it is one of:
  {"$name": "Verdict.NONE"}               a name of the module
  {"$call": "State", "with": {k: value}}  a record made by keyword
  {"$dict": [[key, value], ..]}           a dict
  {"$tuple": [value, ..]}                 a tuple
  {"$float": "nan"}                       a float JSON cannot write
  {"$derived": value}                     the value, of a class derived from its own
"""

import dataclasses
import importlib.util
import json
import platform
import sys
import traceback
from functools import reduce
from pathlib import Path

HERE = Path(__file__).resolve().parent
SHOWN = 20


def load(path):
    spec = importlib.util.spec_from_file_location("core", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules["core"] = module
    spec.loader.exec_module(module)
    return module


def named(core, path):
    return reduce(getattr, path.split("."), core)


def derived(value):
    kind = type("Derived", (type(value),), {})
    if dataclasses.is_dataclass(value):
        return kind(**{field.name: getattr(value, field.name) for field in dataclasses.fields(value)})
    return kind(value)


def value_of(core, form):
    if isinstance(form, list):
        return [value_of(core, item) for item in form]
    if not isinstance(form, dict):
        return form
    if "$name" in form:
        return named(core, form["$name"])
    if "$call" in form:
        fields = {name: value_of(core, item) for name, item in form["with"].items()}
        return named(core, form["$call"])(**fields)
    if "$dict" in form:
        return {value_of(core, key): value_of(core, item) for key, item in form["$dict"]}
    if "$tuple" in form:
        return tuple(value_of(core, item) for item in form["$tuple"])
    if "$derived" in form:
        return derived(value_of(core, form["$derived"]))
    return float(form["$float"])


def writable(record):
    """The names through which the record can be changed."""
    names = ["__dict__"] if hasattr(record, "__dict__") else []
    for field in dataclasses.fields(record):
        try:
            setattr(record, field.name, getattr(record, field.name))
            names.append(field.name)
        except dataclasses.FrozenInstanceError:
            pass
    return names


ASKED = {
    "distinct": lambda *values: len(set(values)),
    "equal": lambda one, other: one == other,
    "members": lambda enum: [[member.name, member.value] for member in enum],
    "writable": writable,
}


def answer(core, target, args):
    if args is None:
        return named(core, target)
    if isinstance(target, dict):
        return ASKED[target["ask"]](*args)
    if isinstance(target, list):
        return [named(core, name)(*args) for name in target]
    return named(core, target)(*args)


def same(actual, expected):
    """Equal, and printed alike: True == 1 == 1.0 is not enough."""
    return type(actual) is type(expected) and actual == expected and repr(actual) == repr(expected)


def failure(core, row):
    """The line that says how the module missed the row, or None."""
    target, args, expected = row
    what = f"{target} of {json.dumps(args)}"
    try:
        expected = value_of(core, expected)
        args = value_of(core, args)
        before = repr(args)
        actual = answer(core, target, args)
        if repr(args) != before:
            return f"{what} wrote to its argument, now {args!r}"
        if same(actual, expected):
            return None
        return f"{what} answers {actual!r}, the model answers {expected!r}"
    except Exception as error:
        return f"{what} raised {error!r}, the model answers {expected!r}"


def verdict(oldest, package):
    if sys.version_info[:2] < tuple(int(part) for part in oldest.split(".")):
        return {"step": "version", "version": platform.python_version()}
    if package in sys.stdlib_module_names:
        return {"step": "module", "lines": [f"{package} is a module of the standard library"]}
    try:
        core = load(HERE / "core.py")
    except BaseException:
        return {"step": "load", "lines": traceback.format_exc().splitlines()}
    rows = json.loads((HERE / "rows.json").read_text(encoding="utf-8"))
    failures = [line for line in (failure(core, row) for row in rows) if line is not None]
    if failures:
        return {"step": "replay", "failures": len(failures), "lines": failures[:SHOWN]}
    return {"version": platform.python_version(), "replayed": len(rows)}


if __name__ == "__main__":
    print(json.dumps(verdict(*sys.argv[1:])))
