// Replays the rows of ./rows.mjs against the module named on the command line.
// Answers on stdout "replayed <rows> <host> <version>" when every row holds.
// Exit 2: the module did not load. Exit 3: a row does not hold.
//
// A row is [target, args, expected]:
//   target "a.b", args [..]    the function a.b of the module answers expected
//   target "a", args null      the export a is expected
//   target "a", "frozen"       that the export a is frozen is expected
//   target ["a", ..], args     the answers of these functions, in order, are expected
//   target null, args null     the names the module exports are expected
import { inspect, isDeepStrictEqual } from "node:util";
import rows from "./rows.mjs";

const SHOWN = 20;

async function load(path) {
  try {
    return await import(path);
  } catch (error) {
    console.log(String(error?.stack ?? error));
    process.exit(2);
  }
}

const core = await load(process.argv[2]);

const resolve = (target) => target.split(".").reduce((from, name) => from[name], core);

function answer(target, args) {
  if (target === null) return Object.keys(core).sort();
  if (args === null) return resolve(target);
  if (args === "frozen") return Object.isFrozen(resolve(target));
  if (Array.isArray(target)) return target.map((name) => resolve(name)(...args));
  return resolve(target)(...args);
}

// A frozen argument makes a module that writes to one throw.
function frozen(value) {
  if (typeof value === "object" && value !== null) Object.values(Object.freeze(value)).forEach(frozen);
  return value;
}

const show = (value) => inspect(value, { depth: 6, breakLength: Infinity });

function failure([target, args, expected]) {
  const what = `${show(target)} of ${show(args)}`;
  try {
    const actual = answer(target, frozen(args));
    return isDeepStrictEqual(actual, expected)
      ? null
      : `${what} answers ${show(actual)}, the model answers ${show(expected)}`;
  } catch (error) {
    return `${what} threw ${error}, the model answers ${show(expected)}`;
  }
}

const failures = rows.map(failure).filter((line) => line !== null);
if (failures.length > 0) {
  console.log(`failures ${failures.length}`);
  for (const line of failures.slice(0, SHOWN)) console.log(line);
  process.exitCode = 3;
} else {
  // deno and bun name a node too, the one they stand in for.
  const host = ["bun", "deno", "node"].find((name) => process.versions[name]);
  console.log(`replayed ${rows.length} ${host} ${process.versions[host]}`);
}
