// Puts the rows of rows.json to the compiled replay program worker.js beside it.
//
// A row is [target, args, expected]. The program answers one value for each row,
// in order. Prints one JSON object on stdout:
//   {"version": "v22.22.1", "replayed": 120}  every row holds
//   {"failures": 2, "lines": [..]}            rows that do not hold
//
// An answer is compared as JSON text carries it, where -0 is 0.
"use strict";

const { readFileSync } = require("node:fs");
const { join } = require("node:path");
const { isDeepStrictEqual } = require("node:util");

const SHOWN = 20;
const LONGEST = 600;

const rows = JSON.parse(readFileSync(join(__dirname, "rows.json"), "utf8"));

const carried = (value) => (value === undefined ? undefined : JSON.parse(JSON.stringify(value)));

const failure = ([target, args, expected], answer) =>
  isDeepStrictEqual(answer, expected)
    ? []
    : [
        `${target} of ${JSON.stringify(args)} answers ${JSON.stringify(answer)}, ` +
          `the model answers ${JSON.stringify(expected)}`,
      ];

const verdict = (answers) => {
  if (!Array.isArray(answers) || answers.length !== rows.length) {
    return { failures: 1, lines: [`the program answers ${JSON.stringify(answers)}`] };
  }
  const lines = rows.flatMap((row, index) => failure(row, carried(answers[index])));
  return lines.length === 0
    ? { version: process.version, replayed: rows.length }
    : { failures: lines.length, lines: lines.slice(0, SHOWN).map((line) => line.slice(0, LONGEST)) };
};

const { Elm } = require("./worker.js");

const app = Elm.ReplayGate_.init({ flags: rows.map(([target, args]) => [target, args]) });

app.ports.answers_.subscribe((answers) => console.log(JSON.stringify(verdict(answers))));
