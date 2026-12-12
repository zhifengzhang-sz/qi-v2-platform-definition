# Opening

## Where it stands

- Milestones 1 to 3 are done (`docs/milestones.md`). 0.1.0 and 0.2.0 are released, on `origin` with their tags.
- Milestone 4, the contract specs and the component specs, is in progress. In the Lean: the base, Kafka's topic, the four components and their wiring, and market's and chanlun's contracts (on `main`, in no release yet). No component's spec is in the Lean yet.
- Acquisition's design is being worked out from the vendor's stream: `docs/designs/acquisition.md`, with its evidence in `docs/designs/research/stream.md`. It sets the stream's axioms, taken from Kafka as the model of a stream, against the stream the vendor provides. The vendor's stream holds none of them. The raw topic is the log of the vendor's statements, each bar as the vendor gave it with the time it was read, and watermarks. Kafka is the implementation's choice, not the definition's: a stream is a Kahn log.
- `lean/CleanStream.lean`, with no Kafka in it: the well-formed k-line stream, axiom S (`Valid`); the vendor's feed, a statement read before its window began no word of the vendor's (`Statement.begun`); the clean data of a feed (`CleanOf`), one at most; no process gives it (`no_process`, `no_process_raw`), and none is both live and final (`no_live_final`). Route 1: the clean data made outside the stream by a function that is no process (`construct`), passed in by acquisition (`store_route`). Route 2: the settling rule on the raw topic (`settle`, `settleP`).
- The semi-clean series, what route 2's stream is, defined apart from any rule: a window's settled word, the vendor's last word on it before the first watermark due for it (`SettledWord`, one at most, `SettledWord.mono`); the semi-clean series of a raw topic (`SemiCleanOf`, one at most). With a period above 0: the settling process gives it on every raw topic, finite or endless, whatever is said late (`settleP_semiClean`), and every process that does gives what it gives (`semiClean_iff`); on a finite raw topic on time it is the clean data (`SemiCleanOf.clean`); as bars it differs from the clean data only on windows not yet settled and windows spoken of after their due watermark (`settledWord_iff_lastWord`, `SemiCleanOf.bar_iff`), and as k-lines the places after such a window can move. "Clean" is kept for `CleanOf` alone: no process gives the clean data, so route 2's stream is never called clean. Reviewed by the reviewer on Fable 5.2, its findings fixed, rechecked once, the recheck's findings fixed by the session and not rechecked. Built, the axiom audit passed, the export made again.
- What a larger delay gives, and what a reader of the series knows: a late word, a statement read once begun after a watermark due for its window (`LateWord`), comes after its window's cut, so no settled word is taken from its record (`LateWord.after_cut`, `LateWord.of_cut`); `NoLateWord` asks this of statements read once begun alone, and is exactly no late word (`noLateWord_iff`); a larger delay adds no late word (`cut_le`, `LateWord.mono`); a window dated before a k-line of the series is settled, and which bar is its settled word, and whether it has a k-line, do not change as more is read (`SemiCleanOf.mark_before`, `SemiCleanOf.settled_before`, `SemiCleanOf.bar_before`). The `Feed` comment cites the features its claim rests on (3, 6 and 7). Reviewed by the reviewer on Fable 5.2, its three findings fixed and rechecked, the wording fixed and not rechecked.
- `docs/notes/`: one note for each of two definitions, the semi-clean series and market's contract, each explaining the definition and ending with its points for discussion. Written with the researcher's and reviewer's model, Fable 5.2, and checked by it.
- The three topics of a series, in the design (`docs/designs/acquisition.md`, The three topics of a series): the raw topic, acquisition's record of the vendor and the one record of it, the history asked again at set ages among its statements; the semi-clean topic, which acquisition gives from it, the series to work on now; the clean topic, written from outside by the cleaner, a function of the raw record, appended to as windows are confirmed, every record fixed within a version, and made again under its name as a new version when what is published has to change. The corrections and the refused bars are no topic; what that costs a consumer is stated there (What it costs). Reviewed in one round by another session, on Fable 5.2; its findings fixed by that session, the fixes not rechecked.
- `docs/designs/spec.md` and the rest of the Lean do not yet follow acquisition's design.
- The project keeps no decision log. A design lives in `docs/designs/` with its reasoning; what is chosen is a model's parameters, stated in its design (`agents/rules.md`).

## How the work goes

- The design is worked out from the model, for the right platform: each part is argued from what the platform needs and what the model proves, never from a past choice or a record of one.
- From the axioms and each component's objectives down. An objective is what the component makes true of what it publishes. Its requirements are `Prop`s, and a theorem shows that they give the objective. Objectives and features are stated formally, as `Prop`s and theorems, not as comments.
- The owner sets the foundation: the axioms and the objectives. The session works out what follows from the model, writes it in the design with its reasoning, and shows it.
- One component at a time: acquisition first, then warehousing, the engine and visualization.

## The next task

Acquisition's spec on the three topics of a series (`docs/designs/acquisition.md`, The three topics of a series). Acquisition writes the raw topic, computing nothing in it, and gives the semi-clean topic from it; the clean topic is written from outside the working space by the cleaner, an input of the working space; the history asked again is written on the raw topic by acquisition, so the cleaner is a function of the raw record; no topic carries the corrections or the refused bars. `lean/Acquisition.lean` and `lean/Wiring.lean` still hold the earlier design, on Kafka's topic. To work out, from the model: acquisition's input, the raw topic's records; its two topics, the raw topic and the semi-clean series (named for what it holds, its requirement `CleanStream.SemiCleanOf`); the clean topic as an input log of the working space, and what it holds, the front part of a snapshot's clean data before a line, which the Lean does not yet state; the consumer that pushes the raw topic into the database; each topic a named log, Kafka out of the whole Lean (`Workspace`, `Warehousing`, `Visualization`, `MarketModelEngine`); `docs/designs/spec.md` and `docs/acquisition.md` brought to it; the comments on `CleanStream.feed` and `CleanStream.store_route`, which still have acquisition pass the clean series in. The notes' "For the next task" lists were written before the three topics. The design now says what the raw topic's writer must do and that the corrections and the refused bars are no topic; what it leaves open is its What is left. Still open from the notes: `OngoingKLine.index` before its window settles (`docs/notes/definition.market.md`, point 3), with this found: an ongoing k-line without its `index` is a statement, its `asOf` the time read, its rule `asOfNotBeforeDate` exactly `Statement.begun`; the signature's period as a number; and a date too early, which the series is open to across the first read of the history (`docs/notes/definition.semi-clean.md`, point 8). Then the other components the same way, the workflow, and the release 0.3.0. `docs/designs/research/stream.md`, written by the researcher on Fable 5.2, has not had its review by another model.

Its files: `lean/CleanStream.lean` (the raw topic, the settling rule and the semi-clean series), `lean/Acquisition.lean`, `lean/Wiring.lean`, `lean/Workspace.lean`, `lean/Kafka.lean`, `docs/designs/acquisition.md`, `docs/designs/spec.md`.

## Open for the owner

- `main` is ahead of `origin` by the commits since `07e1a81`: the push failed for the SSH key's passphrase, which this shell cannot ask for. `git push origin main` from the owner's shell.
- `make locks-check` (2026-12-12): `qi-v2` current at 1.1.0, the kit at 0.7.0. `nixpkgs` is reported outdated (nixos-26.05 has moved past `ac588ef1c9`, to `1a67909724`); it comes through `qi-v2`, so it moves once `qi-v2-nix` updates its own lock and releases, and then by `nix flake update qi-v2` here.
- The kit's shared rules still ask every project for a `docs/decisions.md`; this project keeps none. Changing the shared rule is the kit's.
- Whether the vendor sends a per-minute bar before its minute ends: only watching its stream settles it, which needs the owner's subscription.
- This project's release: by its tag (`README.md`) or by a release branch, `release/qi-v2-platform-definition`, as the kit's shared rule has it; `origin` has no such branch.
- The researcher saves the PDFs it reads in the session's scratchpad, where its role has it run only what reads.

## Also open

- Each research file's "What it gives the spec" lists the questions each component's design has to answer (`docs/designs/research/`).
- The export does not show the engine's message: `MarketModelEngine.Result` is an inductive, which by `README.md`'s rule (The open parts) has no entry.
- Where the `.proto` of the engine's result message is kept: it is the platform's message, not a contract's.
- The list of `lean/`'s modules has three homes: `lean/lakefile.toml`, and the imports of `dev/axioms.lean` and `dev/parts.lean`.

## Standing rules learnt

- This project reads any project's folder, writing none of it, but one, which this project does not read, as it could mislead. Formal specs of earlier iterations are in other projects, and are read where the definition needs them.
- Research from other projects is taken in as content, with its original sources, never citing or naming a project.
- A fault the session made is fixed by the session without waiting.
- This project gives all the formal specs the rest of the building needs; how another project works is not its concern.
- Verification, the reviewer's round and the checker's `make verify`, runs once, at the end of a piece of work.
- Kafka is the implementation's choice, not the formal spec's.
- A role's run is checked (`make run-check`) as soon as it ends, before the session changes any file.
- Answers and documents are in plain English, in short sentences. Nothing is attributed to the owner, and no design is called a decision.
- A file's name has no `-` or `_`: a `.` takes their place. Names a tool fixes are kept: `lean/lean-toolchain`, `lean/lake-manifest.json`.
