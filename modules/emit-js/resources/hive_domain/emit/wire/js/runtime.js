// --- what a text or a value is refused for -----------------------------------

/**
 * Every reason a text or a value is refused for.
 *
 * @typedef {"not-json" | "too-deep" | "not-unicode" | "not-an-object" | "not-an-array" | "not-a-string" | "not-a-number" | "not-a-boolean" | "unknown-field" | "missing" | "not-an-integer" | "too-small" | "too-large" | "not-finite" | "too-short" | "too-long" | "unknown-name" | "not-a-timestamp"} Reason
 */

/**
 * The first reason a text or a value is not of its type. path is the keys and
 * indexes that lead to it: the names of the JSON when a text is read, the names
 * of the value when one is written.
 *
 * @typedef {{ readonly path: readonly (string | number)[], readonly reason: Reason }} Problem
 */

/**
 * @private
 * @typedef {{ readonly outcome: "invalid", readonly problem: Problem }} Invalid_
 */

/**
 * What reading or writing answers.
 *
 * @template V
 * @typedef {{ readonly outcome: "ok", readonly value: V } | { readonly outcome: "invalid", readonly problem: Problem }} Checked
 */

/**
 * @template V
 * @param {V} value
 * @returns {Checked<V>}
 */
function ok_(value) {
  return { outcome: "ok", value };
}

/**
 * @param {Reason} reason
 * @returns {Invalid_}
 */
function refused_(reason) {
  return { outcome: "invalid", problem: { path: [], reason } };
}

/**
 * @param {string | number} step
 * @param {Problem} problem
 * @returns {Invalid_}
 */
function under_(step, problem) {
  return { outcome: "invalid", problem: { path: [step, ...problem.path], reason: problem.reason } };
}

// --- how a type is read and written ------------------------------------------

/**
 * read takes JSON data, write a value; both answer the other.
 *
 * @private
 * @typedef {{ readonly read: (data: unknown) => Checked<unknown>, readonly write: (value: unknown) => Checked<unknown> }} Kind_
 */

/**
 * @param {(value: unknown) => Checked<unknown>} convert
 * @returns {Kind_}
 */
function alike_(convert) {
  return { read: convert, write: convert };
}

/**
 * True for an object that is no array, Map, Date or the like. It may have a key
 * named constructor, so its constructor is not asked.
 *
 * @param {unknown} value
 * @returns {value is Record<string, unknown>}
 */
function isObject_(value) {
  return Object.prototype.toString.call(value) === "[object Object]";
}

/**
 * Adding zero takes the sign off a zero.
 *
 * @param {number} value
 * @param {number} low
 * @param {number} high
 * @returns {Checked<number>}
 */
function within_(value, low, high) {
  if (value < low) return refused_("too-small");
  if (value > high) return refused_("too-large");
  return ok_(value + 0);
}

/**
 * @param {unknown} value
 * @param {number} low
 * @param {number} high
 * @returns {Checked<number>}
 */
function integer_(value, low, high) {
  if (typeof value !== "number") return refused_("not-a-number");
  if (!Number.isInteger(value)) return refused_("not-an-integer");
  return within_(value, low, high);
}

/**
 * @param {number} low
 * @param {number} high
 * @returns {Kind_}
 */
function int_(low, high) {
  return alike_((value) => integer_(value, low, high));
}

/**
 * @param {number} low
 * @param {number} high
 * @returns {Kind_}
 */
function intText_(low, high) {
  return {
    read: (data) => {
      if (typeof data !== "string") return refused_("not-a-string");
      if (!isUnicode_(data)) return refused_("not-unicode");
      if (!/^(?:0|-?[1-9][0-9]*)$/.test(data)) return refused_("not-an-integer");
      return within_(Number(data), low, high);
    },
    write: (value) => {
      const number = integer_(value, low, high);
      return number.outcome === "ok" ? ok_(String(number.value)) : number;
    },
  };
}

/**
 * @returns {Kind_}
 */
function float_() {
  return alike_((value) => {
    if (typeof value !== "number") return refused_("not-a-number");
    return Number.isFinite(value) ? ok_(value + 0) : refused_("not-finite");
  });
}

/**
 * @returns {Kind_}
 */
function bool_() {
  return alike_((value) => (typeof value === "boolean" ? ok_(value) : refused_("not-a-boolean")));
}

/**
 * @param {number} size
 * @param {number} low
 * @param {number} high
 * @returns {Invalid_ | null}
 */
function missized_(size, low, high) {
  if (size < low) return refused_("too-short");
  return size > high ? refused_("too-long") : null;
}

/**
 * False for a text with half of a surrogate pair. The flag u makes a whole pair
 * one character, so the class matches a half alone.
 *
 * @param {string} text
 * @returns {boolean}
 */
function isUnicode_(text) {
  return !/[\ud800-\udfff]/u.test(text);
}

/**
 * @param {number} low
 * @param {number} high
 * @returns {Kind_}
 */
function text_(low, high) {
  return alike_((value) => {
    if (typeof value !== "string") return refused_("not-a-string");
    if (!isUnicode_(value)) return refused_("not-unicode");
    return missized_(value.length, low, high) ?? ok_(value);
  });
}

/**
 * True when the text, whose shape is right, names a day of the calendar and a
 * time of that day. Date would take February 30 for a day of March.
 *
 * @param {string} text
 * @returns {boolean}
 */
function isDayAndTime_(text) {
  const [year = 0, month = 0, day = 0, hour = 0, minute = 0, second = 0] = text
    .slice(0, 19)
    .split(/[-T:]/)
    .map(Number);
  const leap = year % 4 === 0 && (year % 100 !== 0 || year % 400 === 0);
  const days = month === 2 ? (leap ? 29 : 28) : [4, 6, 9, 11].includes(month) ? 30 : 31;
  return (
    year >= 1 && month >= 1 && month <= 12 && day >= 1 && day <= days && hour <= 23 && minute <= 59 && second <= 59
  );
}

/**
 * @returns {Kind_}
 */
function timestamp_() {
  const shape =
    /^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(?:[.](?:[0-9]{3}|[0-9]{6}|[0-9]{9}))?Z$/;
  return alike_((value) => {
    if (typeof value !== "string") return refused_("not-a-string");
    if (!isUnicode_(value)) return refused_("not-unicode");
    return shape.test(value) && isDayAndTime_(value) ? ok_(value) : refused_("not-a-timestamp");
  });
}

/**
 * What a table of this module holds under a name of the plan.
 *
 * @template T
 * @param {ReadonlyMap<string, T>} table
 * @param {string} name
 * @returns {T}
 */
function known_(table, name) {
  const held = table.get(name);
  if (held === undefined) throw new TypeError(`this module has no type ${name}`);
  return held;
}

/**
 * @param {string} name
 * @returns {Kind_}
 */
function enum_(name) {
  return {
    read: (data) => {
      if (typeof data !== "string") return refused_("not-a-string");
      if (!isUnicode_(data)) return refused_("not-unicode");
      const pair = known_(names_, name).find(([json]) => json === data);
      return pair === undefined ? refused_("unknown-name") : ok_(pair[1]);
    },
    write: (value) => {
      const pair = known_(names_, name).find(([, member]) => member === value);
      return pair === undefined ? refused_("unknown-name") : ok_(pair[0]);
    },
  };
}

/**
 * An index is counted, since an array may have holes that its own methods skip.
 *
 * @param {unknown} value
 * @param {number} low
 * @param {number} high
 * @param {(part: unknown) => Checked<unknown>} convert
 * @returns {Checked<unknown>}
 */
function items_(value, low, high, convert) {
  if (!Array.isArray(value)) return refused_("not-an-array");
  const wrong = missized_(value.length, low, high);
  if (wrong !== null) return wrong;
  const items = [];
  for (let index = 0; index < value.length; index += 1) {
    const item = convert(value[index]);
    if (item.outcome === "invalid") return under_(index, item.problem);
    items.push(item.value);
  }
  return ok_(items);
}

/**
 * @param {Kind_} element
 * @param {number} low
 * @param {number} high
 * @returns {Kind_}
 */
function list_(element, low, high) {
  return {
    read: (data) => items_(data, low, high, element.read),
    write: (value) => items_(value, low, high, element.write),
  };
}

/**
 * Object.fromEntries makes an entry of every key; an assignment to the key
 * __proto__ would be lost. sort compares UTF-16 code units.
 *
 * @param {unknown} value
 * @param {number} low
 * @param {number} high
 * @param {(part: unknown) => Checked<unknown>} convert
 * @returns {Checked<unknown>}
 */
function entries_(value, low, high, convert) {
  if (!isObject_(value)) return refused_("not-an-object");
  const keys = Object.keys(value).sort();
  const wrong = missized_(keys.length, low, high);
  if (wrong !== null) return wrong;
  if (!keys.every(isUnicode_)) return refused_("not-unicode");
  const entries = [];
  for (const key of keys) {
    const part = convert(value[key]);
    if (part.outcome === "invalid") return under_(key, part.problem);
    entries.push([key, part.value]);
  }
  return ok_(Object.fromEntries(entries));
}

/**
 * @param {Kind_} element
 * @param {number} low
 * @param {number} high
 * @returns {Kind_}
 */
function map_(element, low, high) {
  return {
    read: (data) => entries_(data, low, high, element.read),
    write: (value) => entries_(value, low, high, element.write),
  };
}

// --- messages ----------------------------------------------------------------

/**
 * absent: the JSON a missing key stands for, or one of the two symbols below.
 *
 * @private
 * @typedef {{ readonly name: string, readonly json: string, readonly kind: Kind_, readonly absent: unknown }} Field_
 */

const required_ = Symbol("required");
const leftOut_ = Symbol("left out");

/**
 * @param {string} name
 * @param {string} json
 * @param {Kind_} kind
 * @param {unknown} absent
 * @returns {Field_}
 */
function field_(name, json, kind, absent) {
  return { name, json, kind, absent };
}

/**
 * A direction: the names it goes from and to, and whether what an absent field
 * stands for is filled in.
 *
 * @private
 * @typedef {{ readonly from: "json" | "name", readonly to: "json" | "name", readonly part: "read" | "write", readonly fills: (absent: unknown) => boolean }} Side_
 */

/**
 * JSON leaves out any zero.
 *
 * @type {Side_}
 */
const reading_ = { from: "json", to: "name", part: "read", fills: (absent) => typeof absent !== "symbol" };

/**
 * A value may leave out an empty list or map, and no other zero.
 *
 * @type {Side_}
 */
const writing_ = { from: "name", to: "json", part: "write", fills: (absent) => typeof absent === "object" };

/**
 * Only the own keys of an object are fields: every object inherits others.
 *
 * @param {Side_} side
 * @param {string} name
 * @param {unknown} value
 * @returns {Checked<unknown>}
 */
function convertMessage_(side, name, value) {
  const fields = known_(fields_, name);
  if (!isObject_(value)) return refused_("not-an-object");
  const [unknown] = Object.keys(value)
    .filter((key) => !fields.some((field) => field[side.from] === key))
    .sort();
  if (unknown !== undefined) return under_(unknown, refused_("unknown-field").problem);
  const entries = [];
  for (const field of fields) {
    const key = field[side.from];
    const given = Object.hasOwn(value, key) ? value[key] : undefined;
    const held = given === undefined && side.fills(field.absent) ? field.absent : given;
    if (held === undefined && field.absent === leftOut_) continue;
    const part = held === undefined ? refused_("missing") : field.kind[side.part](held);
    if (part.outcome === "invalid") return under_(key, part.problem);
    entries.push([field[side.to], part.value]);
  }
  return ok_(Object.fromEntries(entries));
}

/**
 * @param {string} name
 * @returns {Kind_}
 */
function message_(name) {
  return {
    read: (data) => convertMessage_(reading_, name, data),
    write: (value) => convertMessage_(writing_, name, value),
  };
}

/**
 * True when objects and arrays nest more than 100 deep in value. It goes level by
 * level and takes an object once on each, so a value that holds itself ends.
 *
 * @param {unknown} value
 * @returns {boolean}
 */
function isTooDeep_(value) {
  let level = [value].filter(isContainer_);
  for (let depth = 0; level.length > 0; depth += 1) {
    if (depth === 100) return true;
    const parts = level.flatMap((container) => Object.values(container));
    level = [...new Set(parts)].filter(isContainer_);
  }
  return false;
}

/**
 * @param {unknown} value
 * @returns {value is object}
 */
function isContainer_(value) {
  return typeof value === "object" && value !== null;
}

/**
 * What is made is held to the depth too: a writer fills in empty lists and maps.
 *
 * @param {Side_} side
 * @param {string} name
 * @param {unknown} value
 * @returns {Checked<unknown>}
 */
function converted_(side, name, value) {
  if (isTooDeep_(value)) return refused_("too-deep");
  const made = convertMessage_(side, name, value);
  if (side !== writing_ || made.outcome === "invalid") return made;
  return isTooDeep_(made.value) ? refused_("too-deep") : made;
}

/**
 * Names a message of this module to the functions below. A program takes one of
 * the constants of this module and makes none.
 *
 * @template M
 * @typedef {{ readonly name: string, readonly of?: M }} Type
 */

/**
 * The value that JSON data holds, data being what JSON.parse answers.
 *
 * @template M
 * @param {Type<M>} type
 * @param {unknown} data
 * @returns {Checked<M>}
 */
export function fromJson(type, data) {
  const value = converted_(reading_, type.name, data);
  return /** @type {Checked<M>} */ (value);
}

/**
 * The JSON data that holds value, which is checked on the way.
 *
 * @template M
 * @param {Type<M>} type
 * @param {M} value
 * @returns {Checked<Record<string, unknown>>}
 */
export function toJson(type, value) {
  const data = converted_(writing_, type.name, value);
  return /** @type {Checked<Record<string, unknown>>} */ (data);
}

/**
 * The first problem of value, or null: null is the good answer.
 *
 * @template M
 * @param {Type<M>} type
 * @param {unknown} value
 * @returns {Problem | null}
 */
export function check(type, value) {
  const data = converted_(writing_, type.name, value);
  return data.outcome === "ok" ? null : data.problem;
}

/**
 * A parser that gives up on a deep text throws another error than a SyntaxError.
 *
 * @param {string} text
 * @returns {Checked<unknown>}
 */
function parsed_(text) {
  try {
    return ok_(JSON.parse(text));
  } catch (error) {
    return refused_(error instanceof SyntaxError ? "not-json" : "too-deep");
  }
}

/**
 * The value that a JSON text holds.
 *
 * @template M
 * @param {Type<M>} type
 * @param {string} text
 * @returns {Checked<M>}
 */
export function decode(type, text) {
  const data = parsed_(text);
  return data.outcome === "ok" ? fromJson(type, data.value) : data;
}

/**
 * The JSON text that holds value, which is checked on the way.
 *
 * @template M
 * @param {Type<M>} type
 * @param {M} value
 * @returns {Checked<string>}
 */
export function encode(type, value) {
  const data = toJson(type, value);
  return data.outcome === "ok" ? ok_(JSON.stringify(data.value)) : data;
}
