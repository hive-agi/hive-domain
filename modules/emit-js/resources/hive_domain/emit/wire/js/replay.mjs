// Holds the generated module named on the command line to cases.json and
// names.json beside this file. Runs in node and in deno.
//
// Answers one JSON object on stdout:
//   {"host": "node v22.22.1", "replayed": 120}        every row holds
//   {"step": "load", "lines": [..]}                   the module did not load
//   {"step": "replay", "failures": 2, "lines": [..]}  rows that do not hold
//
// cases.json is the document of hive-domain.wire.vectors. names.json says what the
// module calls things:
//   messages    {name: {"type", "fields": [[json, field, kind, absent] ..]}}
//   enums       {name: [[json, value] ..]}
//   operations  [{"client", "method", "methods", "path", "input", "output"} ..]
//   exports     the values the module exports, sorted
//   codes       [code ..]
//   inferred    {HTTP status: code}, for an answer that names no code
//
// kind is a word, or {"message" | "enum": name} or {"list" | "map": kind}. absent
// is {"zero": json}, "left-out" or "refused".
//
// A row is a case, an enum, an operation, or the exports with what JSON has no
// case for. A value a case holds is
// built here from the names and unchecked, so the module's own reader is never
// asked what is right.
//
// A case that is "unwritten" is read, and what was read is not written.
import { readFileSync } from "node:fs";
import process from "node:process";
import { inspect, isDeepStrictEqual } from "node:util";

const SHOWN = 20;
// A value refused for one of these when read is refused for it when written.
const SHARED = [
  "too-small", "too-large", "too-short", "too-long", "not-finite", "not-a-timestamp", "not-unicode", "too-deep",
];

const { deno } = process.versions;
const HOST = deno === undefined ? `node ${process.version}` : `deno ${deno}`;

const read = (name) => JSON.parse(readFileSync(new URL(name, import.meta.url), "utf8"));
const show = (value) => inspect(value, { depth: 8, breakLength: Infinity });
// Tells 0 from -0, and an absent key from one that holds undefined.
const same = isDeepStrictEqual;
const isObject = (value) => Object.prototype.toString.call(value) === "[object Object]";

// True for the one decimal text of an integer of any size.
function isDecimal(data) {
  try {
    return typeof data === "string" && String(BigInt(data)) === data;
  } catch {
    return false;
  }
}

// A frozen argument makes a module that writes to one throw.
function frozen(value) {
  const open = [value];
  while (open.length > 0) {
    const part = open.pop();
    if (typeof part === "object" && part !== null) open.push(...Object.values(Object.freeze(part)));
  }
  return value;
}

// JSON data that no value of the module can stand for.
class NoValue extends Error {}

// Values of the module made from JSON data, unchecked.
class Builder {
  constructor(names) {
    this.names = names;
  }

  // With bare, the empty lists and maps that data leaves out are left out.
  message(name, data, bare = false) {
    if (!isObject(data)) return data;
    const { fields } = this.names.messages[name];
    if (Object.keys(data).some((key) => !fields.some(([json]) => json === key))) throw new NoValue();
    const entries = [];
    for (const [json, field, kind, absent] of fields) {
      if (Object.hasOwn(data, json)) entries.push([field, this.value(kind, data[json], bare)]);
      else if (isObject(absent) && !(bare && typeof absent.zero === "object")) entries.push([field, this.value(kind, absent.zero)]);
    }
    return Object.fromEntries(entries);
  }

  value(kind, data, bare = false) {
    if (kind === "int-text") {
      if (typeof data === "number") throw new NoValue();
      return isDecimal(data) ? Number(data) : data;
    }
    // JSON may say a zero with a sign; a value has none.
    if (typeof data === "number") return data === 0 ? 0 : data;
    if (!isObject(kind)) return data;
    const [[what, of]] = Object.entries(kind);
    if (what === "message") return this.message(of, data, bare);
    if (what === "enum") return this.member(of, data);
    if (what === "list" && Array.isArray(data)) return data.map((item) => this.value(of, item, bare));
    if (what === "map" && isObject(data)) {
      return Object.fromEntries(Object.entries(data).map(([key, item]) => [key, this.value(of, item, bare)]));
    }
    return data;
  }

  // A text that JSON has for no member may be the value of one.
  member(name, data) {
    const members = this.names.enums[name];
    const found = members.find(([json]) => json === data);
    if (found === undefined && members.some(([, value]) => value === data)) throw new NoValue();
    return found === undefined ? data : found[1];
  }

  // The path of the JSON, with the fields in place of the JSON names.
  fieldPath(kind, path) {
    if (path.length === 0) return [];
    const [step, ...rest] = path;
    const [[what, of]] = Object.entries(kind);
    if (what !== "message") return [step, ...this.fieldPath(of, rest)];
    const [, field, inner] = this.names.messages[of].fields.find(([json]) => json === step);
    return [field, ...this.fieldPath(inner, rest)];
  }

  // The kind of what stands at the path of the JSON.
  kindAt(kind, path) {
    if (path.length === 0) return kind;
    const [step, ...rest] = path;
    const [[what, of]] = Object.entries(kind);
    if (what !== "message") return this.kindAt(of, rest);
    return this.kindAt(this.names.messages[of].fields.find(([json]) => json === step)[2], rest);
  }

  // True when a value refused as problem says when read is refused so when written.
  // An integer of 64 bits and an enum are texts in JSON alone.
  isShared(name, { path, reason }) {
    if (reason !== "not-unicode") return SHARED.includes(reason);
    const kind = this.kindAt({ message: name }, path);
    return kind !== "int-text" && kind.enum === undefined;
  }
}

// value with -0 for every 0 in it.
function signed(value) {
  if (value === 0) return -0;
  if (Array.isArray(value)) return value.map(signed);
  if (!isObject(value)) return value;
  return Object.fromEntries(Object.entries(value).map(([key, part]) => [key, signed(part)]));
}

const DAYS = [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];

const ok = (value) => ({ outcome: "ok", value });
const invalid = (problem) => ({ outcome: "invalid", problem });
const failed = (failure) => ({ outcome: "failed", failure });

const differs = (what, answer, expected) =>
  same(answer, expected) ? null : `${what} answers ${show(answer)}, not ${show(expected)}`;

// The first line of the calls, or null.
const first = (...judges) => judges.reduce((line, judge) => line ?? judge(), null);

class Judge {
  constructor(core, names, cases) {
    this.core = core;
    this.names = names;
    this.cases = cases;
    this.builder = new Builder(names);
  }

  type(name) {
    return this.core[this.names.messages[name].type];
  }

  // What is wrong with how the module answers a case that is right.
  right({ type: name, text, json }) {
    const { core } = this;
    const type = this.type(name);
    const data = JSON.parse(json);
    const value = frozen(this.builder.message(name, data));
    const encoded = core.encode(type, value);
    return first(
      () => differs("decode", core.decode(type, text), ok(value)),
      () => differs("fromJson", core.fromJson(type, frozen(JSON.parse(text))), ok(value)),
      () => differs("check", core.check(type, value), null),
      () => differs("toJson", core.toJson(type, value), ok(data)),
      () => (encoded.outcome === "ok" ? null : `encode answers ${show(encoded)}`),
      () => differs("the text of encode", JSON.parse(encoded.value), data),
      () => differs("toJson of zeros with a sign", core.toJson(type, signed(value)), ok(data)),
      () => this.sparse(name, value, data),
      () => this.missing(name, value),
    );
  }

  // Nothing stands for another field than those when a value is written.
  missing(name, value) {
    for (const [, field, , absent] of this.names.messages[name].fields) {
      if (absent !== "refused" && !(isObject(absent) && typeof absent.zero !== "object")) continue;
      const { [field]: _left, ...others } = value;
      const line = differs(`check without ${field}`, this.core.check(this.type(name), others), {
        path: [field],
        reason: "missing",
      });
      if (line !== null) return line;
    }
    return null;
  }

  // An optional field may hold undefined, and an empty list or map be left out.
  sparse(name, value, data) {
    const entries = [];
    for (const [, field, , absent] of this.names.messages[name].fields) {
      const empty = isObject(absent) && typeof absent.zero === "object" && same(value[field], absent.zero);
      if (Object.hasOwn(value, field) && !empty) entries.push([field, value[field]]);
      if (!Object.hasOwn(value, field)) entries.push([field, undefined]);
    }
    const answer = this.core.toJson(this.type(name), Object.fromEntries(entries));
    return differs("toJson without what may be left out", answer, ok(data));
  }

  // What is wrong with how the module answers a case that is wrong.
  wrong({ type: name, text, problem }) {
    const { core, builder } = this;
    const type = this.type(name);
    const read = differs("decode", core.decode(type, text), invalid(problem));
    if (read !== null || problem.reason === "not-json") return read;
    let value;
    try {
      value = builder.message(name, JSON.parse(text));
    } catch (error) {
      if (error instanceof NoValue) return null;
      throw error;
    }
    const written = core.toJson(type, frozen(value));
    if (written.outcome !== "invalid") return `toJson writes ${show(value)}, which cannot be read`;
    const path = builder.isShared(name, problem) ? builder.fieldPath({ message: name }, problem.path) : null;
    return first(
      () => differs("encode", core.encode(type, value), written),
      () => differs("check", core.check(type, value), written.problem),
      () => path && differs("toJson", written, invalid({ path, reason: problem.reason })),
    );
  }

  // What is wrong with how the module answers a case that is read and not written.
  unwritten({ type: name, text, unwritten: problem }) {
    const { core, builder } = this;
    const type = this.type(name);
    const data = JSON.parse(text);
    const value = frozen(builder.message(name, data));
    return first(
      () => differs("decode", core.decode(type, text), ok(value)),
      ...[value, frozen(builder.message(name, data, true))].flatMap((given) => [
        () => differs("toJson", core.toJson(type, given), invalid(problem)),
        () => differs("encode", core.encode(type, given), invalid(problem)),
        () => differs("check", core.check(type, given), problem),
      ]),
    );
  }

  case(row) {
    if ("unwritten" in row) return this.unwritten(row);
    return "json" in row ? this.right(row) : this.wrong(row);
  }

  exports() {
    return differs("the module", Object.keys(this.core).sort(), this.names.exports);
  }

  // Values that JSON has no case for, in place of a whole message.
  strangers() {
    const [name] = Object.keys(this.names.messages);
    const strangers = [undefined, null, [], new Map(), new Date(0), () => ({}), "x", 1];
    const itself = [];
    itself.push(itself, itself);
    const nested = (depth) => JSON.parse("[".repeat(depth) + "]".repeat(depth));
    const reasons = [[itself, "too-deep"], [nested(101), "too-deep"], [nested(100), "not-an-object"]];
    return first(
      ...reasons.flatMap(([value, reason]) => [
        () => differs("check of a deep value", this.core.check(this.type(name), value), { path: [], reason }),
        () => differs("fromJson", this.core.fromJson(this.type(name), value), invalid({ path: [], reason })),
      ]),
      ...strangers.map((value) => () =>
        differs(`check of ${show(value)}`, this.core.check(this.type(name), value), {
          path: [],
          reason: "not-an-object",
        })
      ),
      () => {
        try {
          this.core.check({ name: "constructor" }, {});
          return "a type that is none is taken";
        } catch (error) {
          return error instanceof TypeError ? null : `a type that is none throws ${error}`;
        }
      },
    );
  }

  // The last day of every month is one and the day after it is none.
  calendar() {
    for (const [message, { fields }] of Object.entries(this.names.messages)) {
      const field = fields.find(([, , kind]) => kind === "timestamp")?.[1];
      const sample = field && this.sample(message);
      if (!sample) continue;
      const check = (month, day) => {
        const text = `2026-${String(month).padStart(2, "0")}-${day}T00:00:00Z`;
        return this.core.check(this.type(message), { ...sample, [field]: text });
      };
      return first(
        ...DAYS.flatMap((days, index) => [
          () => differs(`check of ${index + 1}-${days}`, check(index + 1, days), null),
          () =>
            differs(`check of ${index + 1}-${days + 1}`, check(index + 1, days + 1), {
              path: [field],
              reason: "not-a-timestamp",
            }),
        ]),
      );
    }
    return null;
  }

  // Every member of an enum is written as its name and read back.
  enum(name) {
    for (const [message, { fields }] of Object.entries(this.names.messages)) {
      const at = fields.find(([, , kind]) => same(kind, { enum: name }));
      const sample = at && this.sample(message);
      if (!sample) continue;
      const [json, field] = at;
      for (const [text, member] of this.names.enums[name]) {
        const written = this.core.toJson(this.type(message), { ...sample, [field]: member });
        const line = differs(`${member} of ${name}`, written.value?.[json], text);
        if (line !== null) return line;
      }
      return differs(
        `the JSON name for a member of ${name}`,
        this.core.check(this.type(message), { ...sample, [field]: `${this.names.enums[name][0][0]} ` }),
        { path: [field], reason: "unknown-name" },
      );
    }
    return null;
  }

  // The value of the last case of a message that is right.
  sample(name) {
    const row = this.cases.findLast((row) => row.type === name && "json" in row);
    return row && this.builder.message(name, JSON.parse(row.json));
  }

  // A value of a message that is refused when it is written, if a case has one.
  broken(name) {
    const row = this.cases.findLast((row) => row.type === name && row.problem?.path.length > 0 &&
      SHARED.includes(row.problem.reason));
    return row && this.builder.message(name, JSON.parse(row.text));
  }

  async operation({ client, method, methods, path, input, output }) {
    const { core, names } = this;
    const request = frozen(this.sample(input));
    const answer = this.sample(output);
    const body = core.encode(this.type(output), answer).value;
    const sent = [];
    const through = (status, text) => core[client]((...args) => {
      sent.push(args);
      return Promise.resolve({ status, body: text });
    });
    const call = (status, text, value = request) => through(status, text)[method](value);
    const lines = [
      differs("the client", Object.keys(through(200, body)).sort(), methods),
      differs("a call", await call(200, body), ok(answer)),
      differs("what was sent", sent, [[path, core.encode(this.type(input), request).value]]),
    ];
    const broken = this.broken(input);
    if (broken !== undefined) {
      const problem = core.check(this.type(input), broken);
      const message = `request: ${problem.path.join(".")}: ${problem.reason}`;
      const expected = failed({ code: "invalid_argument", message, problem });
      lines.push(differs("a bad request", await call(200, body, broken), expected));
      lines.push(differs("what was sent of it", sent.length, 1));
    }
    for (const code of names.codes) {
      const said = await call(418, JSON.stringify({ code, message: "why" }));
      lines.push(differs(`a call that fails: ${code}`, said, failed({ code, message: "why" })));
    }
    for (const status of [...Object.keys(names.inferred).map(Number), 201, 418, 500]) {
      const code = names.inferred[status] ?? "unknown";
      for (const text of ["", "<html>", "[]", "null", '{"code":"no_code"}', '{"code":["internal"],"message":1}']) {
        lines.push(differs(`${status} with ${text}`, await call(status, text), failed({ code, message: "" })));
      }
    }
    lines.push(this.unread(await call(200, "{"), "answer: not-json", { path: [], reason: "not-json" }));
    lines.push(
      this.unread(await call(200, '{"zz":{}}'), "answer: zz: unknown-field", { path: ["zz"], reason: "unknown-field" }),
    );
    lines.push(await this.thrown(client, method, request));
    return lines.find((line) => line !== null) ?? null;
  }

  unread(answer, message, problem) {
    return differs("a call with a bad answer", answer, failed({ code: "internal", message, problem }));
  }

  async thrown(client, method, request) {
    const fault = new Error("no network");
    try {
      await this.core[client](() => Promise.reject(fault))[method](request);
      return "what the transport throws is lost";
    } catch (error) {
      return error === fault ? null : `another error than the transport's: ${error}`;
    }
  }

  // [what, judge] of every row.
  rows() {
    return [
      ["exports", () => this.exports() ?? this.strangers() ?? this.calendar()],
      ...Object.keys(this.names.enums).map((name) => [name, () => this.enum(name)]),
      ...this.cases.map((row) => [`${row.type} (${row.note}) of ${row.text.slice(0, 200)}`, () => this.case(row)]),
      ...this.names.operations.map((operation) => [operation.path, () => this.operation(operation)]),
    ];
  }
}

// The line that says how the module missed the row, or null.
async function failure([what, judge]) {
  try {
    const wrong = await judge();
    return wrong === null ? null : `${what}: ${wrong}`;
  } catch (error) {
    return `${what}: threw ${error?.stack ?? error}`;
  }
}

async function verdict(path) {
  let core;
  try {
    core = await import(path);
  } catch (error) {
    return { step: "load", lines: String(error?.stack ?? error).split("\n") };
  }
  const failures = [];
  const rows = new Judge(core, read("names.json"), read("cases.json").cases).rows();
  for (const row of rows) {
    const line = await failure(row);
    if (line !== null) failures.push(line);
  }
  return failures.length > 0
    ? { step: "replay", failures: failures.length, lines: failures.slice(0, SHOWN) }
    : { host: HOST, replayed: rows.length };
}

console.log(JSON.stringify(await verdict(process.argv[2])));
