from __future__ import annotations

import json
import math
import re
from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass
from dataclasses import field as _field
from datetime import datetime
from enum import Enum
from typing import Any, Literal, Protocol, TypeVar

# --- what a text or a value is refused for -----------------------------------


@dataclass(frozen=True, slots=True)
class Problem:
    """The first reason a text or a value is not of its type.

    path is the keys and indexes that lead to it: the names of the JSON when a
    text is read, the names of the attributes when a value is written.
    """

    path: tuple[str | int, ...]
    reason: str

    def __str__(self) -> str:
        return ".".join(map(str, self.path)) + ": " + self.reason if self.path else self.reason


def _refused(reason: str) -> Problem:
    return Problem((), reason)


def _under(step: str | int, problem: Problem) -> Problem:
    return Problem((step, *problem.path), problem.reason)


# --- how a type is read and written ------------------------------------------


@dataclass(frozen=True, slots=True)
class _Kind:
    """read takes JSON data, write a value; both answer the other or a Problem."""

    read: Callable[[Any], Any]
    write: Callable[[Any], Any]


_HALF_A_PAIR = re.compile(r"[\ud800-\udfff]")


def _is_unicode(text: str) -> bool:
    """False for a text with a surrogate: Python holds a whole pair as one character."""
    return _HALF_A_PAIR.search(text) is None


def _units(text: str) -> bytes:
    """The UTF-16 code units of text: what its length and its order go by."""
    return text.encode("utf-16-be", "surrogatepass")


def _sized(low: int, high: int | None, size: int, value: Any) -> Any:
    if size < low:
        return _refused("too-short")
    if high is not None and size > high:
        return _refused("too-long")
    return value


def _is_number(value: object) -> bool:
    return isinstance(value, (int, float)) and not isinstance(value, bool)


def _double(value: Any) -> float:
    try:
        return float(value)
    except OverflowError:
        return math.inf


def _within(low: int, high: int, value: Any) -> Any:
    if value < low:
        return _refused("too-small")
    if value > high:
        return _refused("too-large")
    return int(value)


def _int(low: int, high: int) -> _Kind:
    def read(data: Any) -> Any:
        if not _is_number(data):
            return _refused("not-a-number")
        if not _double(data).is_integer():
            return _refused("not-an-integer")
        return _within(low, high, data)

    def write(value: Any) -> Any:
        if not _is_number(value):
            return _refused("not-a-number")
        if not isinstance(value, int):
            return _refused("not-an-integer")
        return _within(low, high, value)

    return _Kind(read, write)


_INTEGER = re.compile("0|-?[1-9][0-9]*")


def _int_text(low: int, high: int) -> _Kind:
    write_number = _int(low, high).write

    def read(data: Any) -> Any:
        if not isinstance(data, str):
            return _refused("not-a-string")
        if not _is_unicode(data):
            return _refused("not-unicode")
        if not _INTEGER.fullmatch(data):
            return _refused("not-an-integer")
        # Longer than any bound; Python refuses to read thousands of digits.
        if len(data) > 20:
            return _refused("too-small" if data.startswith("-") else "too-large")
        return _within(low, high, int(data))

    def write(value: Any) -> Any:
        number = write_number(value)
        return number if isinstance(number, Problem) else str(number)

    return _Kind(read, write)


def _float() -> _Kind:
    def convert(value: Any) -> Any:
        if not _is_number(value):
            return _refused("not-a-number")
        number = _double(value)
        # Adding zero takes the sign off a zero.
        return number + 0.0 if math.isfinite(number) else _refused("not-finite")

    return _Kind(convert, convert)


def _bool() -> _Kind:
    def convert(value: Any) -> Any:
        return value if isinstance(value, bool) else _refused("not-a-boolean")

    return _Kind(convert, convert)


def _text(low: int = 0, high: int | None = None) -> _Kind:
    def convert(value: Any) -> Any:
        if not isinstance(value, str):
            return _refused("not-a-string")
        if not _is_unicode(value):
            return _refused("not-unicode")
        return _sized(low, high, len(_units(value)) // 2, value)

    return _Kind(convert, convert)


_TIMESTAMP = re.compile(
    "([0-9]{4})-([0-9]{2})-([0-9]{2})T([0-9]{2}):([0-9]{2}):([0-9]{2})"
    "(?:[.](?:[0-9]{3}|[0-9]{6}|[0-9]{9}))?Z"
)


def _timestamp() -> _Kind:
    def convert(value: Any) -> Any:
        if not isinstance(value, str):
            return _refused("not-a-string")
        if not _is_unicode(value):
            return _refused("not-unicode")
        parts = _TIMESTAMP.fullmatch(value)
        if parts is None:
            return _refused("not-a-timestamp")
        try:
            year, month, day, hour, minute, second = map(int, parts.groups())
            datetime(year, month, day, hour, minute, second)
        except ValueError:
            return _refused("not-a-timestamp")
        return value

    return _Kind(convert, convert)


def _enum(enum: type[Enum]) -> _Kind:
    def read(data: Any) -> Any:
        if not isinstance(data, str):
            return _refused("not-a-string")
        if not _is_unicode(data):
            return _refused("not-unicode")
        member = _NAMES[enum].get(data)
        return _refused("unknown-name") if member is None else member

    def write(value: Any) -> Any:
        for name, member in _NAMES[enum].items():
            if member is value:
                return name
        return _refused("unknown-name")

    return _Kind(read, write)


def _each(parts: Iterable[tuple[Any, Any]], convert: Callable[[Any], Any]) -> Any:
    """The [step, converted part] of every part, or the first problem."""
    converted = []
    for step, part in parts:
        value = convert(part)
        if isinstance(value, Problem):
            return _under(step, value)
        converted.append((step, value))
    return converted


def _list(element: _Kind, low: int = 0, high: int | None = None) -> _Kind:
    def items(value: Any, convert: Callable[[Any], Any]) -> Any:
        sized = _sized(low, high, len(value), value)
        return sized if isinstance(sized, Problem) else _each(enumerate(value), convert)

    def read(data: Any) -> Any:
        if not isinstance(data, list):
            return _refused("not-an-array")
        found = items(data, element.read)
        return found if isinstance(found, Problem) else tuple(item for _, item in found)

    def write(value: Any) -> Any:
        if not isinstance(value, (list, tuple)):
            return _refused("not-an-array")
        found = items(value, element.write)
        return found if isinstance(found, Problem) else [item for _, item in found]

    return _Kind(read, write)


def _map(element: _Kind, low: int = 0, high: int | None = None) -> _Kind:
    def entries(value: Any, convert: Callable[[Any], Any]) -> Any:
        if not isinstance(value, Mapping):
            return _refused("not-an-object")
        sized = _sized(low, high, len(value), value)
        if isinstance(sized, Problem):
            return sized
        for key in value:
            if not isinstance(key, str):
                return Problem((key,), "not-a-string")
        if not all(map(_is_unicode, value)):
            return _refused("not-unicode")
        found = _each(((key, value[key]) for key in sorted(value, key=_units)), convert)
        return found if isinstance(found, Problem) else dict(found)

    return _Kind(lambda data: entries(data, element.read), lambda value: entries(value, element.write))


# --- messages ----------------------------------------------------------------


class Message:
    """What every message of this module is."""

    __slots__ = ()


_REQUIRED = object()
_LEFT_OUT = object()


@dataclass(frozen=True, slots=True)
class _Field:
    """absent: the JSON a missing key stands for, or one of the two above."""

    name: str
    json: str
    kind: _Kind
    absent: Any = _REQUIRED


def _message(message: type[Message]) -> _Kind:
    def read(data: Any) -> Any:
        if not isinstance(data, dict):
            return _refused("not-an-object")
        fields = _FIELDS[message]
        unknown = data.keys() - {field.json for field in fields}
        if unknown:
            return Problem((min(unknown, key=_units),), "unknown-field")
        values = {}
        for field in fields:
            held = data.get(field.json, field.absent)
            if held is _LEFT_OUT:
                continue
            value = _refused("missing") if held is _REQUIRED else field.kind.read(held)
            if isinstance(value, Problem):
                return _under(field.json, value)
            values[field.name] = value
        return message(**values)

    def write(value: Any) -> Any:
        if type(value) is not message:
            return _refused("not-an-object")
        data = {}
        for field in _FIELDS[message]:
            held = getattr(value, field.name)
            if held is None and field.absent is _LEFT_OUT:
                continue
            written = _refused("missing") if held is None else field.kind.write(held)
            if isinstance(written, Problem):
                return _under(field.name, written)
            data[field.json] = written
        return data

    return _Kind(read, write)


_DEEPEST = 100


def _parts(value: Any) -> Iterable[Any]:
    """What a message, a map or a list holds."""
    if isinstance(value, Message):
        return [getattr(value, field.name) for field in _FIELDS.get(type(value), ())]
    return value.values() if isinstance(value, Mapping) else value


def _is_too_deep(value: Any) -> bool:
    """True when messages, maps and lists nest more than _DEEPEST deep in value.

    It goes level by level and takes a part once on each, so a list that holds
    itself ends.
    """
    level = [value]
    for _ in range(_DEEPEST + 1):
        held = {id(part): part for part in level if isinstance(part, (Message, Mapping, list, tuple))}
        if not held:
            return False
        level = [part for container in held.values() for part in _parts(container)]
    return True


_M = TypeVar("_M", bound=Message)


def from_json(message: type[_M], data: object) -> _M | Problem:
    """The message that JSON data holds, data being what json.loads answers."""
    if _is_too_deep(data):
        return _refused("too-deep")
    read: _M | Problem = _message(message).read(data)
    return read


def to_json(value: Message) -> dict[str, Any] | Problem:
    """The JSON data that holds value, which is checked on the way."""
    if _is_too_deep(value):
        return _refused("too-deep")
    written: dict[str, Any] | Problem = _message(type(value)).write(value)
    return written


def check(value: Message) -> Problem | None:
    """The first problem of value, or None: None is the good answer."""
    written = to_json(value)
    return written if isinstance(written, Problem) else None


def _no_constant(name: str) -> Any:
    raise ValueError(name)


def _number(digits: str) -> int | float:
    """The integer of a JSON text. One too long for any double is read as one: Python
    refuses to read thousands of digits."""
    return int(digits) if len(digits) <= 400 else float(digits)


def decode(message: type[_M], text: str) -> _M | Problem:
    """The message that a JSON text holds."""
    try:
        data = json.loads(text, parse_int=_number, parse_constant=_no_constant)
    except RecursionError:
        return _refused("too-deep")
    except ValueError:
        return _refused("not-json")
    return from_json(message, data)


def encode(value: Message) -> str | Problem:
    """The JSON text that holds value, which is checked on the way."""
    data = to_json(value)
    if isinstance(data, Problem):
        return data
    return json.dumps(data, separators=(",", ":"), allow_nan=False)


# --- operations --------------------------------------------------------------

Code = Literal[
    "canceled",
    "unknown",
    "invalid_argument",
    "deadline_exceeded",
    "not_found",
    "already_exists",
    "permission_denied",
    "resource_exhausted",
    "failed_precondition",
    "aborted",
    "out_of_range",
    "unimplemented",
    "internal",
    "unavailable",
    "data_loss",
    "unauthenticated",
]

_STATUS: dict[Code, int] = {
    "canceled": 499,
    "unknown": 500,
    "invalid_argument": 400,
    "deadline_exceeded": 504,
    "not_found": 404,
    "already_exists": 409,
    "permission_denied": 403,
    "resource_exhausted": 429,
    "failed_precondition": 400,
    "aborted": 409,
    "out_of_range": 400,
    "unimplemented": 501,
    "internal": 500,
    "unavailable": 503,
    "data_loss": 500,
    "unauthenticated": 401,
}

# The code of an answer that names none, by its HTTP status.
_INFERRED: dict[int, Code] = {
    400: "internal",
    401: "unauthenticated",
    403: "permission_denied",
    404: "unimplemented",
    429: "unavailable",
    502: "unavailable",
    503: "unavailable",
    504: "unavailable",
}


@dataclass(frozen=True, slots=True)
class Failure:
    """Why an operation has no answer.

    problem is there when a request or an answer broke its type on this side.
    """

    code: Code
    message: str = ""
    problem: Problem | None = None


Transport = Callable[[str, str], tuple[int, str]]
"""Takes the path of an operation and the JSON text of a request, POSTs it with
the content type application/json, and answers the HTTP status and the body. What
it raises, the caller of the client gets."""


def _failed(failure: Failure) -> tuple[int, str]:
    body = {"code": failure.code, "message": failure.message}
    return _STATUS[failure.code], json.dumps(body, separators=(",", ":"))


def _failure(status: int, body: str) -> Failure:
    try:
        data = json.loads(body, parse_int=_number)
    except (ValueError, RecursionError):
        data = None
    held = data if isinstance(data, dict) else {}
    message = held.get("message")
    named = [code for code in _STATUS if code == held.get("code")]
    return Failure(
        named[0] if named else _INFERRED.get(status, "unknown"),
        message if isinstance(message, str) else "",
    )


def _called(send: Transport, path: str, request: Message, output: type[_M]) -> _M | Failure:
    text = encode(request)
    if isinstance(text, Problem):
        return Failure("invalid_argument", f"request: {text}", text)
    status, body = send(path, text)
    if status != 200:
        return _failure(status, body)
    answer = decode(output, body)
    if isinstance(answer, Problem):
        return Failure("internal", f"answer: {answer}", answer)
    return answer


_Operation = tuple[type[Message], type[Message], Callable[[Any], Message | Failure]]


def _answering(operations: Mapping[str, _Operation]) -> Transport:
    def send(path: str, text: str) -> tuple[int, str]:
        if path not in operations:
            return _failed(Failure("unimplemented", f"no operation {path}"))
        request_type, answer_type, operation = operations[path]
        request = decode(request_type, text)
        if isinstance(request, Problem):
            return _failed(Failure("invalid_argument", f"request: {request}"))
        answer = operation(request)
        if isinstance(answer, Failure):
            return _failed(answer)
        body = encode(answer) if type(answer) is answer_type else _refused("not-an-object")
        if isinstance(body, Problem):
            return _failed(Failure("internal", f"answer: {body}"))
        return 200, body

    return send
