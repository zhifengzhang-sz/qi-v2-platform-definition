# Milestones

## 1. The platform's formal definition

**What.** The platform defined in Lean on Kahn process networks: the base (logs, processes, networks), Kafka's topic, the four components (acquisition, warehousing, visualization, the market model engine) and their wiring, every claim proved from the base up, so that the platform's projects can be rebuilt on it.

**Stands.** Drafted: every file of `lean/` builds, and its 51 theorems are proved on Lean's standard axioms. It was reviewed three times: an earlier draft by the other model (the base found sound, its wording fixed, its seven points decided and in the Lean), then `lean/` by reading (the base sound, no theorem's statement weaker than its comment), after which acquisition was made simpler: three kinds of data, no corrected raw series, no reset in the working space; then `lean/`, the docs and the package by the other model, each finding checked against the sources. The third review's findings are settled but one, which is the kit's: among them, a table of the database is a set of rows, and the definition holds each part to its shape. The wording the second review found is settled: each comment of `lean/` it named says what its definitions and theorems say, or names what it assumes. `make lean` checks at every commit that no constant of `lean/` rests on any axiom but Lean's three (`dev/axioms.lean`).

## 2. The first release

**What.** The product `qi-v2-platform-definition` 0.1.0, tagged `qi-v2-platform-definition-0.1.0`, so that a project pins the tag over HTTPS with no login.

**Stands.** Done: 0.1.0 is the commit tagged `qi-v2-platform-definition-0.1.0`, which passes `make verify`; its number is in `flake.nix`, `PRODUCTS.md` and `README.md` (Changes). It is on `origin`, with its tag.

## 3. The open parts, exported

**What.** The definition's open parts in a form its users can read: `export/parts.json`, one entry for every field of every structure of `lean/`, made by Lean from the definition and checked by make to be what Lean gives, given in each release from `qi-v2-platform-definition` 0.2.0 on.

**Stands.** Done: `dev/parts.lean` makes it (`make parts`), `make parts-check` checks it at every commit, and the package gives it; 0.2.0 is the commit tagged `qi-v2-platform-definition-0.2.0`. It is on `origin`, with its tag.

## 4. The contract specs and the component specs

**What.** The definition's two parts: the contract specs, the formal definition of market's and chanlun's contracts, their records and their rules, held here and taken by the contracts at a release; and the component specs, each component's objectives, requirements and features, each requirement a `Prop` its processes meet; so that no data type of a component is open, and a component that gives nothing meets no spec. Its design: `docs/designs/spec.md`.

**Stands.** Designed: `docs/designs/spec.md` is the spec of both parts, acquisition's design from the vendor's stream is `docs/designs/acquisition.md`, its stream the raw topic's semi-clean series, defined and shown to be what the settling process gives (`lean/CleanStream.lean`); acquisition is two parts, the online, two processes, and the offline, a function and no process, and the spec of each is in the Lean (`Acquisition.Spec`), the working space wired on its three topics; warehousing's spec is in the Lean (`Warehousing.Spec`, of every schema), the wiring's warehousing on the raw topic alone. In the Lean: the contract specs, `lean/Contract/Market.lean` and `lean/Contract/Chanlun.lean`, each record's rules and what it is for it to keep its contract, each field saying what it is; the components taking them; the topics as the spec gives them, each a named log, one of each kind, named by the naming from the series' signature, no two of one name in a working space or across `Workspaces`. The guides for the contracts' implementations, `docs/guide/market.md` and `docs/guide/chanlun.md`. The research each component's spec rests on, `docs/designs/research/`. Then: the engine's and visualization's specs in the Lean, each component's guide, the export carrying each component's objectives and features, and the workflow by which the platform is built; then the release 0.3.0.
