# The contract specs and the component specs

The platform's definition has two parts. The contract specs are the formal definition of each contract the platform uses, market's and chanlun's: its records and its rules. The component specs say what each component must do: its objectives, its features, and its requirements, each requirement a `Prop` its processes meet. Acquisition's design is `docs/designs/acquisition.md`. How an implementation follows each contract is in `docs/guide/`.

## What it guarantees

- Every message of a working space is a contract's record or made of them, but acquisition's own: its records (`CleanStream.Record`), each a statement or a watermark, and the marks of the clean topic's lines (`Acquisition.Published`). The semi-clean topic carries market's `KLine`; the clean topic carries `KLine` and the marks of its lines; the engine's topic carries its results, each one of chanlun's records.
- A working space is one series, of one signature: the security, the market, the exchange, the source and the k-line's period. Acquisition has one topic of each kind, raw, semi-clean and clean, and the engine one. Each topic is a named log, its name made from the signature and its kind, so no two topics of a working space have one name (`Wiring.names_distinct`).
- Each component's spec is a structure of `Prop`s, one for each requirement. Acquisition's and warehousing's are in the Lean (`Acquisition.Spec`, `Warehousing.Spec`). The consumers' spec, the merge of the semi-clean and the clean topics, is not yet in the Lean, and neither are the engine's and visualization's.
- Every process of a working space is a Kahn process: more input never takes back output, and no output waits for the end of the input. A working space is one process of its input logs. Acquisition alone reads the input logs: the vendor's records, which its online part reads, and a version of the clean topic, which its offline part gives from outside the network, because no process gives the clean data of every finite raw topic (`CleanStream.no_process_raw`). No requirement asks a process to merge logs by arrival, which no process does (`Kahn.no_arrival_merge`).
- The Lean is a definition, not code to run. What a component does in code is its own project's: a spec says what a component gives, not how.
- Every claim is proved, on Lean's three axioms alone (`dev/axioms.lean`); a statement that is a modelling choice says so.
- The definition's open parts are exported, one entry for every field of every structure of `lean/` (`export/parts.json`, `README.md`).

## Order

The system obeys three axioms of order: the worker's library gives its results in the right order; the publisher publishes them in that order; the order of what is published is kept. An axiom here is what the system obeys, not a Lean `axiom`.

| Axiom | How the design satisfies it | How what is built is verified to hold it |
|---|---|---|
| The worker's library gives its results in the right order | the engine's results are its worker's, in the order the worker gives them | of the library, by its own checks; of the worker, that it passes the library's results on in the library's order |
| The publisher publishes them in that order | the engine's publisher writes each result as the worker gives it, in that order, to its topic | the engine's code writes each result in turn, by a producer whose retries keep order (Kafka's idempotent producer, say) |
| The order of what is published is kept | each topic is one log (`lean/Topic.lean`), which an implementation carries so that its order is kept: Kafka, say, a topic of one partition | each topic has one partition, each reader reads it from its start, retention removes no record before it is read, and at each position `n` of the semi-clean topic, and of the clean topic's k-lines, a reader finds the k-line of index `n` |

## The contract specs

A contract is its records and its rules. A record is a structure, field for field the message of the contract's `.proto`, each field's doc comment saying what it is and in what unit. A rule is a name and what holds of a record that keeps it (`Rule`). A record's rules are a list, and `broken rules x` gives the names of the rules `x` breaks. That a record keeps its contract is a structure of `Prop`s, one field for each of its rules: `KLine.Keeps`, `OngoingKLine.Keeps`, `MergedBar.Keeps`, `Fractal.Keeps`, `Line.Keeps`, `Segment.Keeps`, `Move.Keeps`, `Consolidation.Keeps`.

Each contract is a module of its own, in its own namespace: `lean/Contract/Market.lean` (`Market`: the K-line and the ongoing K-line) and `lean/Contract/Chanlun.lean` (`Chanlun`: the merged bar 包含, the 分型, the line 笔, the 线段, the 走势 and the 中枢). They import nothing. The contract takes them from the definition at a release. On the wire a record crosses as Protobuf, a message of the `.proto`; the rules are applied within the workers that use them.

A field of type `Nat` holds a uint64. That no field of a record the platform writes passes 2⁶⁴ − 1 is a modelling choice: a series' `index` reaches 2⁶⁴ only after 2⁶⁴ k-lines.

## The data

| What | Its type |
|---|---|
| a k-line, semi-clean or clean | market's `KLine` |
| acquisition's record | `CleanStream.Record`: a statement, the bar the vendor gave and when it was read (`CleanStream.Statement`), or a watermark |
| the input logs | the vendor's records; a version of the clean topic |
| the clean topic's message | `Acquisition.Published`: a `KLine`, or the mark of a line, a date, which ends each publication |
| a topic | a named log: its name and the type of its messages (`Topic`) |
| the messages of acquisition's topics | records on the raw topic, `KLine` on the semi-clean topic, `Acquisition.Published` on the clean topic (`Acquisition.Kind.Msg`) |
| the messages of the engine's topic | `MarketModelEngine.Result`, one of chanlun's six records |
| what warehousing pushes | the raw topic's records, each kept in its table with its place |
| what visualization gives | for each topic it reads, a log of its messages |

Market's `OngoingKLine` is carried by no topic: the semi-clean and the clean topics carry `KLine`, each a window's last word as of its settling or its snapshot. A last word is a statement read once its window had begun, not necessarily once it had ended: that it is the complete bar rests on the vendor saying the window again after it ends, which the Lean does not require (`docs/designs/acquisition.md`, What is left, the per-minute bar). What `OngoingKLine.index` holds before its window settles is open (`docs/notes/definition.market.md`, point 3).

The naming is one function of a signature and a kind to a topic's name, losing neither (`Wiring.Naming`). Each topic of a working space is named by it (`Wiring.acqTopic`, `Wiring.engineTopic`). Working spaces side by side share one naming, and no two have one signature (`Workspaces`).

## The component specs

### Acquisition

**Objectives.** Give the working space its series from the vendor on three topics: the raw topic, the one record of the vendor; the semi-clean topic, the series to work on now; the clean topic, the clean data, confirmed. Its design is `docs/designs/acquisition.md`.

**Features.** Two parts (`Acquisition`). The online part is two processes (`Acquisition.Online`): the vendor's one reader writes the raw topic, and the second gives the semi-clean topic from it. The offline part is a function of a snapshot of the raw record (`Acquisition.Offline`): it makes the snapshot's clean data and publishes it on the clean topic up to a line, each publication ending with the mark of its line.

**Requirements** (`Acquisition.Spec`, for a period `p` and a settling delay `d`):
- `online.raw`: the raw topic is the records read: nothing refused, merged, changed or added.
- `online.semiClean`: the semi-clean topic is the raw topic's semi-clean series (`CleanStream.SemiCleanOf`).
- `offline.clean`: what the offline part makes of a snapshot is the snapshot's clean data (`CleanStream.CleanOf`). This stands until the cleaning algorithm is worked out (`docs/designs/acquisition.md`, The cleaning algorithm).

Not required: what the design asks of the raw topic's writer (the order received, a watermark only once everything up to it is read, the history asked again), which the online part's input holds already, a modelling choice; and what the clean topic holds, its publications, lines and marks, and its tie to the offline part's clean data, which are the design's (`docs/designs/acquisition.md`). The Lean does not show that the specs can be met.

### The consumers' merge

The engine and visualization each read the semi-clean and the clean topics, two series each with its own places, and merge them into the current k-line series: the clean topic's k-lines up to its line, then the semi-clean topic's k-lines after it. Where a publication of the clean topic changes the current series behind its end, the consumer computes again from the first changed window. The merge is to be defined in the Lean, and the engine's and visualization's specs stated of the series it gives.

### Warehousing

**Objectives.** Keep the raw topic in the database, every record with its place: the raw record, from which acquisition's offline part reads its snapshots. No other topic is pushed.

**Features.** One consumer for each schema, the same for every topic of it. A table is a set of rows, each a pushed message with its place in its log, marked with the log it is from (`Workspace.tableRows`), so that a log can be read back from its table. That a row is a message with its place is a modelling choice: an implementation keeps the message's offset, say.

**Requirements** (`Warehousing.Spec`): `consumer`: for every schema and every log of messages, what it pushes is the log's messages, in order.

### The market model engine

**Objectives.** Give 缠论's records of its series on a topic of its own, for visualization.

**Features.** Optional: a working space may lack it. It works on the current k-line series it merges from the semi-clean and the clean topics (The consumers' merge), and its results name places of that series. It is a worker, which gives its results, and a publisher, which writes them to its topic. Each message of that topic is one result (`MarketModelEngine.Result`). How the worker computes its results is the worker's library's.

**Requirements** (`MarketModelEngine.Spec`, not yet in the Lean), for every input, its series being the current series it merges:
- `records`: every result keeps its rules (`Result.Keeps`).
- `refers`: each position a result names is the `index` of a k-line of its series it has read; each bar a result names is the `mIndex` of a merged bar among its results.
- `covers`: each k-line of its series it has read that keeps market's rules is, by its `index`, from the `start` to the `end` of a merged bar among its results.
- `publish`: its topic holds its results, in the order its worker gives them.

Not required: that its results are right by 缠论's lessons, which no contract states.

### Visualization

**Objectives.** Show the current series, and the engine's results when the engine is there, as a chart in an HTML page.

**Features.** A pure consumer, writing no topic. It reads the semi-clean and the clean topics and the engine's topic when there is one, and gives one log for each topic it reads: one log of two topics' records would merge by arrival. The chart is drawn from the current series it merges from its logs of the semi-clean and the clean topics, as the engine merges them.

**Requirements** (`Visualization.Spec`, not yet in the Lean): `chart`: for each topic it reads, its log is that topic's messages, in order.

### The working space

`Wiring` holds each component and joins them: warehousing reads the raw topic; the engine and visualization read the semi-clean and the clean topics, and visualization the engine's. `Workspaces` holds working spaces side by side, each one a wiring makes, of one naming, no two of one signature, and no table written by two of them.
