# qi-v2-platform-definition

The platform's formal definition in Lean 4, on Kahn process networks (Kahn, 1974). It defines and proves; it does not run. Every definition is checked by Lean, and every claim about the definitions is a theorem Lean proves, on Lean's standard axioms only. What each component does in code is its own project's; this is what that code must satisfy. What the project owns, gives and takes is `PRODUCTS.md`.

## What it defines

| File | Holds |
|---|---|
| `lean/Kahn/Domain.lean` | domains: partial orders with a least element in which every chain has a least upper bound; pairs and families of them |
| `lean/Kahn/Process.lean` | a process: a function meeting Kahn's condition (more input never takes back output; no output waits for the end of the input); composition, pairs, families; the least fixed point |
| `lean/Kahn/Network.lean` | a network: its equations and their least solution, which is again a process (Kahn's theorem) |
| `lean/Kahn/Log.lean` | a log: an append-only sequence of messages, finite or endless, ordered by prefix; every log is the limit of its finite prefixes; no view that replaces a message already given, as compaction and retention do, is a process |
| `lean/Kahn/Prefix.lean` | a process from a function on finite lists that only adds to its output as its input grows: its output for a log is the limit of its outputs for the log's finite prefixes |
| `lean/Kahn/Merge.lean` | no process merges two logs by arrival |
| `lean/Kahn/Rows.lean` | a set of rows: messages in no order, or each with its place, so that a log is read back from them; several logs into one set of rows is a process |
| `lean/Contract/Market.lean` | market's contract, its formal definition: its records, the K-line and the ongoing K-line, field for field its `.proto`'s messages, each field saying what it is; its rules, each a name and what holds of a record that keeps it; and what it is for a record to keep its contract (`KLine.Keeps`, …), exactly when it breaks none of its rules |
| `lean/Contract/Chanlun.lean` | 缠论's contract, its formal definition: its records, the merged bar, the 分型, the line, the 线段, the 走势 and the 中枢, each field saying what it is; its rules, each of one record alone; and what it is for a record to keep its contract (`MergedBar.Keeps`, …) |
| `lean/Topic.lean` | a topic: a named log, its name and the type of its messages; how an implementation carries it is the implementation's |
| `lean/Acquisition.lean` | acquisition, its three topics, raw, semi-clean and clean, and its two parts with the spec of each: the online part, two processes, whose spec has the raw topic be its input, the vendor's records with their watermarks already, and, the period above 0, fixes the semi-clean topic; the offline part, a function of a snapshot of the raw record, whose spec has it make the snapshot's clean data, one series, as no process does for every snapshot; the clean topic, that clean data's front part before a line, which only grows while no window before the line has its last word changed, and grows only if each k-line it holds is still the vendor's last word; the two parts of an acquisition that meets its spec agreeing, wholly on a raw topic on time, the period above 0, and on each window settled and not said again after; acquisition in a working space, the online part's processes and a version of the clean topic passed on; a series' signature (`docs/acquisition.md` explains it) |
| `lean/Warehousing.lean` | warehousing: the warehouse consumer, one for each schema, what it pushes for a topic a log of the type of its messages |
| `lean/Visualization.lean` | visualization: a pure consumer of the semi-clean topic, the clean topic and the engine's, giving one log for each, of the type of its messages, from which the chart is drawn |
| `lean/MarketModelEngine.lean` | the market model engine (optional): a worker on the semi-clean topic and the clean topic, two series, giving its results, each one of chanlun's records, and a publisher writing them to its own topic |
| `lean/Workspace.lean` | the working space: the four components wired by the topics, acquisition alone reading the input logs (in a working space the wiring makes, the vendor's records and a version of the clean topic its offline part gives from outside the network), the system one process of them; a table of the database the rows pushed into it, each message with its place, in no order, so that a snapshot of a log is read back from it |
| `lean/Wiring.lean` | the components as one working space, of one series, the engine optional: each topic named by the naming from the series' signature and its kind, no two of one name; the raw topic of acquisition's records, the others of contracts' records or made of them; what the whole system comes to, and, of an acquisition that meets its spec, what its three topics hold; a snapshot of the raw record read back from its table; several working spaces side by side, each one a wiring makes, of one naming, no two of one signature |
| `lean/CleanStream.lean` | the well-formed k-line stream, a log of market's k-lines, each at its place, their dates rising, each keeping market's rules; the vendor's feed, the log of its statements as read, its features shown on a sample feed; the clean data of a feed, one at most, and that no process gives it, nor is both live and final; route 1, the clean data made outside the stream from a snapshot, by a function that is no process, and passed into the stream by acquisition; route 2, the settling rule on the raw topic, always a well-formed k-line stream, at each moment, with no late word, the clean data of the windows settled so far, the clean data on a raw topic on time, and giving whatever any correct rule gives; the semi-clean series of a raw topic, of each window its settled word, the vendor's last word as of the first watermark due for it, one at most, which the settling process gives on every raw topic and is the one process to give, the clean data on a raw topic on time, and differing from it only on windows not yet settled or said again after a watermark due for them; the front part of a snapshot's clean data before a line, the clean data of its statements on the windows before the line, which only grows while no window before the line has its last word changed, and grows only if each k-line it holds is still the vendor's last word |

The design behind the definitions, with its reasoning: `docs/designs/`. How an implementation follows each definition, what it must give and how that is checked: `docs/guide/`.

## The product

`qi-v2-platform-definition` is a flake package of `lean/`, the Lake package `qi-v2-platform-definition`, as source, with this file, `LICENSE` and `export/parts.json`, the definition's open parts (below), for a taker's Lake, on `x86_64-linux`. In the package the files of `lean/` are at its root, beside this file, `LICENSE` and `export/parts.json`, and nothing else of the repository is there: the other paths this file and the Lean's comments name (`docs/`, `PRODUCTS.md`, `dev/`, the make targets) are the repository's. Its Lean is the one `lean/lean-toolchain` names, 4.35.0-rc3. Its release is 0.2.0, the tag `qi-v2-platform-definition-0.2.0`; a release is a tag `qi-v2-platform-definition-<version>` (Changes, below), read over HTTPS with no login.

## The open parts

`export/parts.json` gives the definition's open parts, so that what each product of the platform must give is read from the definition itself. Lean makes it from the definition, by `dev/parts.lean` (Checking it, below). It is a JSON object: `version`, the release's version, and `parts`, one entry for every field of every structure `lean/` declares, classes among them; a structure's fields are its own, a parent's (`Kahn.Domain.toPoset`) among them. The entries are sorted by name, and each has:

- `name`: the field's full Lean name (`Acquisition.Signature.security`).
- `structure`: the structure it is a field of (`Acquisition.Signature`).
- `type`: its type as Lean prints it in its structure, as `#print` shows it: the structure's parameters and `self` free, on one line, a proof printed `⋯`.
- `doc`: its doc comment, as Lean holds it with the spaces at its ends trimmed, or empty.
- `uses`: the other parts its type refers to, sorted: a projection of a structure of `lean/` is its field; such a structure, or its constructor, is each of its fields; a definition of `lean/` (an abbreviation, an instance, a `match` helper) refers to what it comes to, unfolded where it is used, its value applied to the arguments it is given; any other constant (a theorem, an inductive type of `lean/` that is not a structure, with its constructors and recursors, or a constant from outside `lean/`) refers to nothing, and the terms it is applied to are read on. Every name in `uses` is the name of an entry.

## Checking it

In the project's shell (`nix develop`), once: `make install`. Then `make lean` builds the definitions, checks every proof, and checks that no constant of `lean/` rests on an axiom other than Lean's three (`dev/axioms.lean`), and `make verify` runs every check a commit requires, once the work tree is what is staged; the pre-commit hook `make install` writes runs it. `make parts` makes `export/parts.json` from `lean/` as built, and `make parts-check`, which `make verify` runs, checks that the file is what Lean gives and that it holds to its form (`dev/parts.check.py`). `make help` lists the targets.

## Changes

- **0.2.0**: the definition's open parts, `export/parts.json` (The open parts), made by Lean from the definition and given in the package; the definition is 0.1.0's.
- **0.1.0**: the first release. The base (Kahn process networks: domains, processes, networks, logs, sets of rows), Kafka's topic, the four components (acquisition, warehousing, visualization, the market model engine) and their wiring; 51 theorems, each proved on Lean's standard axioms only; Lean 4.35.0-rc3.
