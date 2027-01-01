# Where the time of a mutant run goes

`profile.clj` times the guard mutants of the spec in
`test/hive_domain/mutant_speed_fixture.clj` (the four example machines in one
spec) and prints:

- the wall time of each stage: check, compile, judging each mutated machine,
  checking the whole spec again for each mutant of one machine, exporting the
  cases of every machine;
- the calls and the time inside compiling, lowering, exploring and each kind of
  law, without the time of the timed functions they call;
- a sample of the stack: the share of samples each hive-domain function is on;
- `:verdicts-hash`, `:exports-hash` and `:compiled-hash`, equal between two
  versions that kill the same mutants, export the same cases and compile the
  same artifact (functions and schema objects left out).

Run it from the root of the repository:

    clojure -J-Xmx3g -M:dev bench-mutants/profile.clj

To compare with another version of `src`, unpack that version somewhere and put
it in the place of this one:

    clojure -Sdeps '{:paths ["/path/to/other/src" "resources"]}' \
      -J-Xmx3g -M:dev bench-mutants/profile.clj

Set `MUTANT_VERDICTS` to a file name to write the verdicts there: that is how
`test/fixtures/mutants/verdicts.edn` was made. `MUTANT_COMPILED` does the same
for the compiled artifact.

This directory is a tool for this repository. The jar is built from the
`:src-dirs` of `version.edn`, `src` and `resources`, so it is never in the jar.
