// What a call of a generated core costs: deno bench --no-lock modules/emit-js/bench/counter.bench.mjs
import * as core from "../test/hive_domain/golden/web/js/counter.js";

const one = { step: 1 };
const wire = JSON.parse(JSON.stringify(core.json.state.to(core.initial)));

Deno.bench("step, taken", () => { core.step("counter/bump", core.initial, one); });
Deno.bench("step, refused", () => { core.step("counter/bump", { status: "closed", count: 0 }, one); });
Deno.bench("validateState", () => { core.validateState(core.initial); });
Deno.bench("bumpEnabled", () => { core.bumpEnabled(core.initial, one); });
Deno.bench("json.state.from", () => { core.json.state.from(wire); });
