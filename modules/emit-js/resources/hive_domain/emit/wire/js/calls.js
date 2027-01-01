// --- operations --------------------------------------------------------------

/**
 * Every code of a failed call.
 *
 * @typedef {"canceled" | "unknown" | "invalid_argument" | "deadline_exceeded" | "not_found" | "already_exists" | "permission_denied" | "resource_exhausted" | "failed_precondition" | "aborted" | "out_of_range" | "unimplemented" | "internal" | "unavailable" | "data_loss" | "unauthenticated"} Code
 */

/**
 * @type {readonly Code[]}
 */
const codes_ = [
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
];

/**
 * The code of an answer that names none, by its HTTP status.
 *
 * @type {ReadonlyMap<number, Code>}
 */
const inferred_ = new Map([
  [400, "internal"],
  [401, "unauthenticated"],
  [403, "permission_denied"],
  [404, "unimplemented"],
  [429, "unavailable"],
  [502, "unavailable"],
  [503, "unavailable"],
  [504, "unavailable"],
]);

/**
 * Why an operation has no answer. problem is there when a request or an answer
 * broke its type on this side.
 *
 * @typedef {{ readonly code: Code, readonly message: string, readonly problem?: Problem }} Failure
 */

/**
 * What an operation answers.
 *
 * @template A
 * @typedef {{ readonly outcome: "ok", readonly value: A } | { readonly outcome: "failed", readonly failure: Failure }} Called
 */

/**
 * Takes the path of an operation and the JSON text of a request, POSTs it with
 * the content type application/json, and answers the HTTP status and the body.
 * What it throws, the caller of the client gets.
 *
 * @typedef {(path: string, text: string) => Promise<{ readonly status: number, readonly body: string }>} Transport
 */

/**
 * The failure of a request or an answer that broke its type.
 *
 * @param {Code} code
 * @param {string} what
 * @param {Problem} problem
 * @returns {{ readonly outcome: "failed", readonly failure: Failure }}
 */
function broken_(code, what, problem) {
  const at = problem.path.length > 0 ? `${problem.path.join(".")}: ` : "";
  return { outcome: "failed", failure: { code, message: `${what}: ${at}${problem.reason}`, problem } };
}

/**
 * The failure that an answer with another status than 200 tells of.
 *
 * @param {number} status
 * @param {string} body
 * @returns {{ readonly outcome: "failed", readonly failure: Failure }}
 */
function failed_(status, body) {
  const data = parsed_(body);
  const held = data.outcome === "ok" && isObject_(data.value) ? data.value : null;
  const message = held?.["message"];
  return {
    outcome: "failed",
    failure: {
      code: codes_.find((code) => code === held?.["code"]) ?? inferred_.get(status) ?? "unknown",
      message: typeof message === "string" ? message : "",
    },
  };
}

/**
 * @template I, O
 * @param {Transport} send
 * @param {string} path
 * @param {Type<I>} input
 * @param {Type<O>} output
 * @param {I} request
 * @returns {Promise<Called<O>>}
 */
async function called_(send, path, input, output, request) {
  const text = encode(input, request);
  if (text.outcome === "invalid") return broken_("invalid_argument", "request", text.problem);
  const { status, body } = await send(path, text.value);
  if (status !== 200) return failed_(status, body);
  const answer = decode(output, body);
  return answer.outcome === "ok" ? answer : broken_("internal", "answer", answer.problem);
}
