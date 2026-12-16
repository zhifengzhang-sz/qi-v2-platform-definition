# Opening

## Where it stands

- Milestones 1 to 3 are done (`docs/milestones.md`). 0.1.0 and 0.2.0 are released, on `origin` with their tags. Milestone 4 is in progress, nothing of it released.
- The Lean was cut to what the definition needs: 249 theorems to 37, 5,120 lines to about 2,100. What stands: the base (Kahn's logs, processes, networks, rows; no merge by arrival); the contracts, market's and chanlun's records and rules, each with `keeps_iff`; the topics; acquisition's three topics and the spec of its two parts; one theorem on cleaning, that no process gives the clean data of every finite raw topic (`CleanStream.no_process_raw`), so the cleaning is offline; the semi-clean series (`CleanStream.SemiCleanOf`); warehousing's spec; the wiring. Every other theorem, and the definitions only they used, are gone: the settling process and its proofs, the construction of the clean data, the clean topic's publication schedule, the sample feed, the other impossibility results and the optimality results, the wiring's derived theorems, `Kahn/Prefix.lean`. The cut was made from Lean's own dependency graph of the built definitions.
- The docs follow: `docs/designs/acquisition.md` and `docs/designs/spec.md` rewritten short; `docs/acquisition.md` and `docs/notes/definition.semi-clean.md` removed, as they explained what was cut.

## How the work goes

- The design is worked out from the model, for the right platform: each part is argued from what the platform needs, never from a past choice or a record of one.
- An objective is what a component makes true of what it publishes; its requirements are `Prop`s.
- The owner sets the foundation: the axioms and the objectives. The session works out the rest and writes it in the design with its reasoning.

## The next task

The consumers' merge in the Lean: the current k-line series that the engine and visualization make from the semi-clean and the clean topics, the clean topic's k-lines up to its line and the semi-clean topic's after it (`docs/designs/acquisition.md`, The consumers; `docs/designs/spec.md`, The consumers' merge). Then the engine's and visualization's specs stated of it. Its files: `lean/Acquisition.lean` (`Published`), `lean/CleanStream.lean` (`Valid`), `lean/MarketModelEngine.lean`, `lean/Visualization.lean`, `lean/Wiring.lean`.

## Open for the owner

- `main` is ahead of `origin`: the push fails here for the SSH key's passphrase. `git push origin main` from the owner's shell.
- The locks: `make locks-check` at the next session's start.
- The two proposals in `docs/designs/acquisition.md` (What is left): a mark on the semi-clean topic, and the version in the clean topic's name.
- Whether the vendor sends a per-minute bar before its minute ends: only watching its stream settles it, which needs the owner's subscription.
- This project's release: by its tag (`README.md`) or by a release branch, `release/qi-v2-platform-definition`, as the kit's shared rule has it; `origin` has no such branch.
- The kit's shared rules still ask every project for a `docs/decisions.md`; this project keeps none. Changing the shared rule is the kit's.

## Also open

- The research files (`docs/designs/research/`) quote the definition as it was when each was written. They are a record of the research, not of what stands.
- The export does not show three messages, each an inductive, which by `README.md`'s rule (The open parts) has no entry: `MarketModelEngine.Result`, `CleanStream.Record` and `Acquisition.Published`.
- The list of `lean/`'s modules has three homes: `lean/lakefile.toml`, and the imports of `dev/axioms.lean` and `dev/parts.lean`.

## Standing rules learnt

- A theorem is added only where a definition or a spec needs it. The Lean holds the definitions and the specs, not results nothing uses.
- The owner is not asked to choose among theorems or other details of the Lean: the session decides them from what the platform needs.
- This project reads any project's folder, writing none of it, but one, which this project does not read, as it could mislead. Formal specs of earlier iterations are in other projects, and are read where the definition needs them.
- Research from other projects is taken in as content, with its original sources, never citing or naming a project.
- A fault the session made is fixed by the session without waiting.
- This project gives all the formal specs the rest of the building needs; how another project works is not its concern.
- Verification, the reviewer's round and the checker's `make verify`, runs once, at the end of a piece of work.
- Kafka is the implementation's choice, not the formal spec's.
- A role's run is checked (`make run-check`) as soon as it ends, before the session changes any file.
- Answers and documents are in plain English, in short sentences. Nothing is attributed to the owner, and no design is called a decision.
- A file's name has no `-` or `_`: a `.` takes their place. Names a tool fixes are kept: `lean/lean-toolchain`, `lean/lake-manifest.json`.
