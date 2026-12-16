# Milestones

## 1. The platform's formal definition

**What.** The platform defined in Lean on Kahn process networks: the base (logs, processes, networks), Kafka's topic, the four components (acquisition, warehousing, visualization, the market model engine) and their wiring, every claim proved from the base up, so that the platform's projects can be rebuilt on it.

**Stands.** Drafted: every file of `lean/` builds, and its 51 theorems at 0.1.0 are proved on Lean's standard axioms. It was reviewed three times: an earlier draft by the other model (the base found sound, its wording fixed, its seven points decided and in the Lean), then `lean/` by reading (the base sound, no theorem's statement weaker than its comment), after which acquisition was made simpler: three kinds of data, no corrected raw series, no reset in the working space; then `lean/`, the docs and the package by the other model, each finding checked against the sources. The third review's findings are settled but one, which is the kit's: among them, a table of the database is a set of rows, and the definition holds each part to its shape. The wording the second review found is settled: each comment of `lean/` it named says what its definitions and theorems say, or names what it assumes. `make lean` checks at every commit that no constant of `lean/` rests on any axiom but Lean's three (`dev/axioms.lean`).

## 2. The first release

**What.** The product `qi-v2-platform-definition` 0.1.0, tagged `qi-v2-platform-definition-0.1.0`, so that a project pins the tag over HTTPS with no login.

**Stands.** Done: 0.1.0 is the commit tagged `qi-v2-platform-definition-0.1.0`, which passes `make verify`; its number is in `flake.nix`, `PRODUCTS.md` and `README.md` (Changes). It is on `origin`, with its tag.

## 3. The open parts, exported

**What.** The definition's open parts in a form its users can read: `export/parts.json`, one entry for every field of every structure of `lean/`, made by Lean from the definition and checked by make to be what Lean gives, given in each release from `qi-v2-platform-definition` 0.2.0 on.

**Stands.** Done: `dev/parts.lean` makes it (`make parts`), `make parts-check` checks it at every commit, and the package gives it; 0.2.0 is the commit tagged `qi-v2-platform-definition-0.2.0`. It is on `origin`, with its tag.

## 4. The contract specs and the component specs

**What.** The definition's two parts. The contract specs: market's and chanlun's records and rules. The component specs: acquisition's three topics, raw, semi-clean and clean, with the theorem that no process gives the clean data, so that the cleaning is offline; the cleaning algorithm; the consumers' merge of the semi-clean and the clean topics into the current series, and the engine's and visualization's specs stated of it. Its design: `docs/designs/spec.md`, `docs/designs/acquisition.md`.

**Stands.** In the Lean: the contract specs (`lean/Contract/`); the topics, each a named log; acquisition's three topics and the spec of its two parts (`Acquisition.Spec`); the theorem that no process gives the clean data of every finite raw topic (`CleanStream.no_process_raw`); the semi-clean series (`CleanStream.SemiCleanOf`); warehousing's spec; the wiring. The Lean holds these and what they need: 37 theorems, about 2,100 lines. Left, in order: the merge in the Lean, and the engine's and visualization's specs on it; the cleaning algorithm; the release 0.3.0.
