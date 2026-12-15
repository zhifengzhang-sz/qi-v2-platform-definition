# The contract specs and the component specs

The platform's definition has two parts. The contract specs are the formal definition of each contract the platform uses, market's and chanlun's: its records and its rules. The component specs say what each component must do: its objectives, its features, and its requirements, each requirement a `Prop` its processes meet. This document gives the component specs, what the definition holds of a contract, and what the working space gives. What the Lean holds has its home there, each definition's doc comment its own, and this document points to it. Acquisition's design, from the vendor's stream, is `docs/designs/acquisition.md`; how much of it the Lean holds is in `docs/milestones.md`; how an implementation follows each definition, and what is its own, is in `docs/guide/`.

## What it guarantees

- Every message of a working space is a contract's record or made of them, but acquisition's records: the vendor's input log and the raw topic carry them (`CleanStream.Record`), each a statement, the bar the vendor gave and when it was read, or a watermark; whether a statement is market's `OngoingKLine` is open (`docs/notes/definition.market.md`, point 3). The other input log, a version of the clean topic, and the semi-clean and the clean topics carry market's `KLine`; the engine's topic carries its results, each one of chanlun's records; what leaves the system is the messages read.
- A working space is one series, of one signature: the security, the market, the exchange, the source and the k-line's period. Acquisition has one topic of each kind, raw, semi-clean and clean, and the engine one, its series' chanlun results. Each topic is a named log, its name made from the signature and its kind (`Topic`).
- Each component meets its spec, a structure of `Prop`s on its parts, one for each requirement. A component that gives nothing meets no spec: on some input it gives less than its spec asks. Each spec is met by some component, acquisition's with the period above 0, so no spec contradicts itself or Kahn's condition. Acquisition's and warehousing's specs are in the Lean (`Acquisition.Spec`, `Warehousing.Spec`); the engine's and visualization's are to come (`docs/milestones.md`).
- Each of acquisition's series is read back in order from its topic: the semi-clean topic, and the clean topic when it is the version the offline part makes, each a well-formed k-line stream, each k-line holding its place as its `index`, and the raw topic the vendor's records in the order received; the engine's results are read back from its topic in the order its worker gives them (Order).
- Each topic has one writer and any number of readers, and each table of the database one working space. Working spaces side by side share one naming (a parameter of `Workspaces`) and no two have one signature (a field of `Workspaces`), so that no two of their topics have one name (a theorem); and no table is written by two of them (a field of `Workspaces`).
- Every process of a working space is a Kahn process: more input never takes back output, and no output waits for the end of the input. A working space is one process of its input logs, its topics the least solution of its equations. Acquisition alone reads the input logs: the vendor's records, which its online part reads, and a version of the clean topic, which its offline part gives from outside the network. That the clean input log is a version the offline part makes, of a snapshot read from the raw topic's table, is a modelling choice, not a theorem: the network does not give it, and the wiring's theorem on it takes it as hypotheses (`Wiring.clean_topic_of_table`). The offline part is a function of a snapshot and no process, and no process does what it does (`Acquisition.Offline.Spec.not_process`): that is why acquisition has two parts. The others read the topics alone. Within the network only warehousing writes into the database; the offline part, outside it, reads the raw record warehousing pushed and writes the clean store. No requirement asks a process to merge logs by arrival, which no process does (`Kahn.no_arrival_merge`), and a topic is its whole log, never compacted (`Kahn.compaction_not_process`); the clean topic, removed and made again under its name as a new version, is its whole log within each version, not across them (`docs/designs/acquisition.md`, The three topics of a series).
- The Lean is a definition, not code to run: it is checked by its proofs, and `noncomputable` where the limit of logs needs it. What a component does in code is its own project's: a spec says what a component gives, not how.
- Every claim is proved, on Lean's three axioms alone (`dev/axioms.lean`); a statement that is a modelling choice, or taken as given, says so.
- The definition's parts are exported, one entry for every field of every structure of `lean/` (`export/parts.json`, `README.md`): the contracts' records and `Rule`, and each spec's requirements, among them.

## Order

The system obeys three axioms of order: the worker's library gives its results in the right order; the publisher publishes them in that order; the order of what is published is kept. They name no means: the table gives how the design satisfies each, and how what is built is verified to hold it. An axiom here is what the system obeys, not a Lean `axiom`: the definition's proofs rest on Lean's three alone.

| Axiom | How the design satisfies it | How what is built is verified to hold it |
|---|---|---|
| The worker's library gives its results in the right order | the engine's results are its worker's, in the order the worker gives them; of that order the definition asks only what `refers` asks, that a result is given no earlier than the merged bars it names, as no contract states what the right order is | of the library, by its own checks; of the worker, that it passes the library's results on in the library's order, reordering none |
| The publisher publishes them in that order | the engine's publisher writes each result as the worker gives it, in that order, to its topic (`publish`) | in the definition, `publish` is to be a field of the engine's spec, shown to be met by some engine, once that spec is in the Lean; of what is built, the engine's code is verified to meet it: that it writes each result in turn, by a producer whose retries keep order (Kafka's idempotent producer, say) |
| The order of what is published is kept | each topic is one log (`lean/Topic.lean`), which an implementation carries so that its order is kept: Kafka, say, a topic of one partition, within which Kafka keeps order, a message's position standing for its offset; every reader reads a topic's one log, merging none | in the definition, the wiring's theorems on what each topic holds (The working space); the carrier's order is taken as given, as its internals are; of what is built, that each topic has one partition, that each reader reads it from its start, that retention removes no record before it is read, and that what is read keeps the order written: at each position `n` of the semi-clean or the clean topic a reader finds the k-line of index `n`, the raw topic read back is the records as acquisition wrote them, and the engine's topic read back is its results as its worker gave them |

Each of acquisition's series goes in order to its topic, as the engine's results do: the design keeps the order of everything it publishes alike.

## The contract specs

### What the definition holds of a contract

A contract is its records and its rules. A record is a structure, field for field the message of the contract's `.proto`, each field's doc comment saying what it is and in what unit. A rule is a name and what holds of a record that keeps it (`Rule`: `name`, `holds`, and `dec`, that `holds` is decidable). A record's rules are a list, in their order, and `broken rules x` gives the names of the rules `x` breaks, in that order. Each rule is of one record alone.

That a record keeps its contract is a structure of `Prop`s, one field for each of its rules, by the rule's name: `KLine.Keeps`, `OngoingKLine.Keeps`, `MergedBar.Keeps`, `Fractal.Keeps`, `Line.Keeps`, `Segment.Keeps`, `Move.Keeps`, `Consolidation.Keeps`. A record keeps it exactly when it breaks none of its rules: `broken rules x = [] ↔ x.Keeps`, a theorem for each record.

The records and the rules were read from the contract's own Lean in name and meaning unchanged; their home is the definition, and the contract takes them from it at a release, by the names they have. Each contract is a module of its own, in its own namespace: `Contract.Market` (`lean/Contract/Market.lean`, namespace `Market`) and `Contract.Chanlun` (`lean/Contract/Chanlun.lean`, namespace `Chanlun`), so that a contract's own module of its name imports the definition's with no clash. They import nothing, and each has its own `Rule` and `broken`.

A field of type `Nat` holds a uint64: a value with a field past 2⁶⁴ − 1 is no record on the wire, which the contract's reader refuses. That bound is held by the contract's reader alone, not by the records. That no field of a record the platform writes passes it is a modelling choice, not a theorem: a series' `index` reaches 2⁶⁴ only after 2⁶⁴ k-lines.

`broken` and each rule's decision are computable, so that the contracts' program that checks their examples evaluates them. How an implementation of a contract is made from its definition, what is its own, and how it is checked: `docs/guide/market.md`, `docs/guide/chanlun.md`. On the wire a record crosses as Protobuf, a message of the `.proto`, its shape alone: the rules are applied within the workers that use them, which is what the component specs say.

### Market

The K-line and the ongoing K-line, of whatever source gives them: `Market.KLine`, a complete bar, and `Market.OngoingKLine`, a bar still going on, each with its rules and its `Keeps`, in `lean/Contract/Market.lean`, where each field's doc comment says what it is and in what unit.

### Chanlun

The records the algorithm of 缠论 makes beyond the K-line: `Chanlun.MergedBar` (包含's merged bar), `Chanlun.Fractal` (分型), `Chanlun.Line` (笔), `Chanlun.Segment` (线段), `Chanlun.Move` (走势) and `Chanlun.Consolidation` (中枢), each with its rules and its `Keeps`, in `lean/Contract/Chanlun.lean`, whose comment says what the contract says of a value and what it leaves to the records' user.

## The data

Every type a component works on is a contract's record, or made of them:

| What | Its type |
|---|---|
| a k-line, semi-clean or clean | market's `KLine` |
| acquisition's record | `CleanStream.Record`: a statement, the bar the vendor gave and when it was read (`CleanStream.Statement`), or a watermark |
| the input logs | the vendor's records, a log of acquisition's records; a version of the clean topic, a log of `KLine` |
| a topic | a named log: its name and the type of its messages (`Topic`) |
| the messages of acquisition's topics | acquisition's records on the raw topic, `KLine` on the semi-clean and the clean topics (`Acquisition.Kind.Msg`) |
| the messages of the engine's topic | `MarketModelEngine.Result`, one of the engine's results |
| what warehousing pushes | the raw topic's records, each kept in its table with its place |
| what visualization gives | for each topic it reads, a log of its messages |
| what leaves the system | warehousing's push and visualization's logs |

The engine's result, `MarketModelEngine.Result`, is one of chanlun's six records, which one said by its case: `mergedBar`, `fractal`, `line`, `segment`, `move` or `consolidation`, each holding its record. It keeps its rules when its record keeps its record's (`Result.Keeps`). It is the platform's message, made of the chanlun contract's records, not the contract's; on the wire it is a message whose one field of six (Protobuf's `oneof`) is chanlun's message of its record, its `.proto` not the definition's, as a contract's is not.

The semi-clean and the clean topics carry market's `KLine` alone, so a message holding the k-line with its signature, or with the vendor's own fields, is none: a k-line's series is known by its topic's signature. No topic carries the vendor's corrections or the refused bars (`docs/designs/acquisition.md`, What is no topic).

Market's `OngoingKLine` is held with its contract and carried by no topic: the semi-clean and the clean topics carry complete k-lines, a window's k-line once settled or confirmed, so the engine works on no bar still going on, and the chart shows none; a window's statements before it settles are on the raw topic alone.

Beside its components, each a process that meets its spec, a working space chooses its series' signature, the naming, one for every working space side by side, the table the raw topic is pushed into, and whether the engine is there. Every type of a working space, and each topic's name and messages, follow from these.

A topic has one shape, its name and the type of its messages any (`Topic`); warehousing reads topics of any schema, as its consumer is one for each (`Warehousing.Data`), which the wiring fills with the raw topic; and the general working space has its input and output messages any (`Workspace`): what is fixed is every topic and every working space a wiring makes.

### The topics

A series' signature is its security (its ticker), its market (a symbol), its exchange (a symbol), its source (an id: Massive, say, is a source) and its k-line's period (1-minute or daily bars, say), each a string, the exchange held even where the ticker carries it (`Acquisition.Signature`, a field of the wiring: no process of acquisition's depends on it). A topic's kind is one of acquisition's three, raw, semi-clean and clean, or the engine's results. The naming is one function of a signature and a kind to a topic's name, losing neither: two pairs of one name are one pair (`Wiring.Naming`). It is a parameter of the wiring and of `Workspaces`, one for every working space side by side.

Each topic of a working space is named by the naming of its signature and its kind, its messages its kind's (`Wiring.acqTopic`, `Wiring.engineTopic`). So no two topics of a working space have one name (`Wiring.names_distinct`, a theorem), and, as no two working spaces side by side have one signature, no two topics of any of them (`Workspaces.topics_distinct`, a theorem).

A chanlun result series is derived from a k-line series, has no meaning apart from it, and is known by its signature: the engine's topic is named from its series' signature, its results name only k-lines of that series and merged bars among them (`refers`), and an engine reads the semi-clean and the clean series of one signature. Each table is of one working space, so a table holds the raw record of one series alone; a chart and an engine are each of one series.

## The component specs

Each component's spec is a structure of `Prop`s on the component (`Acquisition.Spec`, `Warehousing.Spec`, `MarketModelEngine.Spec`, `Visualization.Spec`), one field for each requirement, its doc comment saying what the requirement asks; acquisition's and warehousing's are in the Lean, the engine's and visualization's are this document's until they are. Its objectives and features are the doc comments of the component's file and structure. An input of a process is what has been read so far, so a requirement on every input says what is given at every moment: no output waits for more input than the requirement names.

The research each component's spec rests on is `docs/designs/research/` (`acquisition.md`, `warehousing.md`, `engine.md`, `visualization.md`): each algorithmic or engineering issue of the component, what is known of it with its sources, the options, and what it gives the component's objectives, requirements and features.

### Acquisition

**Objectives.** Give the working space its series from the vendor on three topics, each named from the series' signature: the raw topic, the vendor's records as read, the one record of the vendor; the semi-clean topic, the series to work on now; the clean topic, the clean data, confirmed. Its design is `docs/designs/acquisition.md`; what its topics hold is defined and proved in `lean/CleanStream.lean`, and acquisition itself is `lean/Acquisition.lean`.

**Features.** Two parts, both acquisition's (`Acquisition`). The online part is two processes (`Acquisition.Online`): the vendor's one reader writes the raw topic, computing nothing in it, the vendor's statements in the order received, a watermark only once everything up to it is read, and the history asked again at set ages written as statements; the settling process gives the semi-clean topic from the raw topic. The offline part is a function of a snapshot of the raw record and no process (`Acquisition.Offline`): it reads the raw record in the database, pushed there by warehousing, makes the snapshot's clean data, kept in the clean store, rows stamped with their snapshot, and feeds the clean topic from it up to a line, the windows it has confirmed. When what the clean topic holds has to change, it is removed and made again under its name, a new version. In a working space a version of the clean topic enters the network as an input log, which acquisition passes on (`Acquisition.run`, `CleanStream.feed`). That the vendor's own form is read into statements before the system's input, and that the input holds the watermarks already, each one true, are modelling choices, not theorems. No topic carries the corrections or the refused bars. One acquisition to a working space.

**Requirements** (`Acquisition.Spec`, for a period `p` and a settling delay `d`; `Acquisition.Online.Spec`, `Acquisition.Offline.Spec`):
- `online.raw`: the raw topic is the records read: nothing refused, merged, changed or added.
- `online.semiClean`: the semi-clean topic is the raw topic's semi-clean series (`CleanStream.SemiCleanOf`): of each window, its settled word, the vendor's last word as of the first watermark due for it. With a period above 0 it fixes the topic, what the settling process gives (`Acquisition.Online.Spec.semiClean_eq`).
- `offline.clean`: what the offline part makes of a snapshot is the snapshot's clean data (`CleanStream.CleanOf`), which fixes it (`Acquisition.Offline.Spec.clean_eq`).

What they give: the clean topic at a line, the front part of a snapshot's clean data (`Acquisition.Offline.topic`), is the clean data of the snapshot's statements on the windows before the line (`Acquisition.Offline.Spec.topic_clean`); while no window before the line has its last word changed, a later snapshot and a later line only add to it (`Acquisition.Offline.Spec.topic_grows`), and it grows only if each k-line it holds is still the vendor's last word and no window before one of them has gained a k-line (`Acquisition.Offline.Spec.topic_grows_only`); the two parts agree, on a raw topic on time wholly, the period above 0 (`Acquisition.Spec.semiClean_eq_clean`), and on any raw topic on each window settled and not said again after (`Acquisition.Spec.bar_iff`).

Not required: what the design asks of the raw topic's writer (the order received, a watermark only once everything up to it is read, the history asked again), which the input holds already; that the line is behind the snapshot; and when a version is made. These are the design's (`docs/designs/acquisition.md`).

### Reading a series back from its topic

The semi-clean topic, and the clean topic when it is the version the offline part makes (`Wiring.clean_topic_version`), are each a well-formed k-line stream (`CleanStream.Valid`): each k-line holds its place in its series as its `index` (market's position), so whatever reads the series finds at each position `n` the k-line of index `n`. The two are two series, each with its own places. The raw topic is acquisition's records in the order received; a snapshot of it is read back from its table by each record's place: of a warehousing that meets its spec, a beginning of the raw topic (`Wiring.raw_snapshot_topic`, Warehousing).

The engine's results are read back alike: its topic holds them in the order its worker gives them (`publish`). A result names k-lines of its series by their `index` and merged bars by their `mIndex`, so it is read with the series it is derived from.

### Warehousing

**Objectives.** Keep the raw topic in the database, every record with its place: the raw record, from which acquisition's offline part reads its snapshots. No other topic is pushed: the clean data is made offline, in the database, and the clean topic is fed from there; the semi-clean topic is a function of the raw topic, made again from it.

**Features.** One consumer for each schema, the same for every topic of it, given by the schema alone; one topic at a time; the raw topic goes into one table (`Wiring.table`); cleaning is acquisition's, not warehousing's. A table is a set of rows, each a pushed message with its place in its log, marked with the log it is from, in no order (`Workspace.tableRows`): several logs into one table is a process (`Kahn.Rows.ofPlacedLogs`). The mark tells two logs' rows apart, and the place lets a log be read back from its table: a snapshot of the raw record read from the raw topic's table is a beginning of what was pushed for it (`Workspace.snapshot_tableRows`, `Wiring.raw_snapshot`), which is how, in the design, acquisition's offline part reads the raw record. That a row is a message with its place is a modelling choice: an implementation keeps the message's offset, say.

**Requirements** (`Warehousing.Spec`, in the Lean): `consumer`: for every schema and every log of messages, what it pushes is the log's messages, in order. A warehousing whose consumer passes each log on meets it (`Warehousing.passing_spec`), and one that pushes nothing meets none (`Warehousing.nothing_no_spec`). What it pushes for a topic of messages `V` is a log of `V`: the row is the message, by the topic's schema, with its place.

### The market model engine

**Objectives.** Give 缠论's records of its series on a topic of its own, for visualization: a result series derived from the semi-clean and the clean series, named from their signature.

**Features.** Optional: a working space may lack it. It reads acquisition's semi-clean topic and clean topic, two series of one signature, each with its own places: a window's place in one need not be its place in the other. It merges the two into the current k-line series, the clean topic's k-lines and then the semi-clean topic's after the clean topic's line, and works on that series: its results name places of it (`docs/designs/acquisition.md`, The readers). Where a publication of the clean topic changes the current series behind its end, the engine computes again from the first changed window. It is a worker, which gives its results, and a publisher, which writes them to its topic. Each message of that topic is one result (`MarketModelEngine.Result`), and the topic is named from its series' signature and its kind. A reader of one record or one level alone, the merged bars say, reads the whole topic and passes over the others. How the worker computes its results, in what order it gives them, and when it gives again a record still going on are the worker's library's.

**Requirements** (`MarketModelEngine.Spec`), for every input, its series being the current series it merges from the two topics it reads, and its results what its worker gives:
- `records`: every result keeps its rules (`Result.Keeps`).
- `refers`: each position a result names (a merged bar's `start`, `end`, `confirmEnd`, `extremes` and `index`) is the `index` of a k-line of its series it has read; each bar a result names (a 分型's `mIndex`; a line's, a 线段's, a 走势's and a 中枢's `start`, `end` and `confirmEnd`) is the `mIndex` of a merged bar among its results.
- `covers`: each k-line of its series it has read that keeps market's rules is, by its `index`, from the `start` to the `end` of a merged bar among its results: one still merging, its `confirmEnd` not set, at the least, so that no k-line waits for a later one.
- `publish`: its topic holds its results, in the order its worker gives them, each message its result.

Not required: that its results are right by 缠论's lessons (how k-lines merge, where a 分型 is), which no contract states; that they come in the right order is an axiom of the system, the library's to hold (Order).

### Visualization

**Objectives.** Show the semi-clean and the clean series, and the engine's results when the engine is there, as a chart in an HTML page.

**Features.** A pure consumer, writing no topic. It reads acquisition's semi-clean topic and clean topic, which it merges into the current k-line series as the engine does, and, when the engine is there, the engine's topic. Without the engine, the chart is drawn from acquisition's topics alone (`Wiring.chart_without_engine`). The chart on the page at any moment is the set of what its logs hold so far, as `Kahn.Rows.ofLogs` makes of them, each record placed by its own positions: a k-line by its `index` and `date`, a result by its record's positions and bars. Which record still going on it draws over which is the page's. A view made of its logs in another form, an indicator say, is in none of them.

**Requirements** (`Visualization.Spec`), for every input:
- `chart`: for each topic it reads, its log is that topic's messages, in order. It gives one log for each topic it reads: one log of two topics' records would merge by arrival (`Kahn.no_arrival_merge`), so no process with one log shows every record it reads. So a visualization reads at least one topic, and one that gives nothing gives less than `chart` asks once a topic it reads holds a message.

### The working space

`Wiring` holds each component and joins them: the engine and visualization read acquisition's semi-clean and clean topics, and visualization the engine's; warehousing reads the raw topic. The wiring's theorems state what the system gives:
- each of acquisition's topics holds what acquisition writes from the input logs alone (`Wiring.raw_topic`, `Wiring.semiClean_topic`, `Wiring.clean_topic`); of an acquisition that meets its spec, the raw topic is the vendor's records (`Wiring.raw_topic_spec`), the semi-clean topic, the period above 0, what the settling process gives of them (`Wiring.semiClean_topic_spec`), and a version of the clean topic its offline part makes of a snapshot at a line holds the clean data of the snapshot's statements on the windows before the line (`Wiring.clean_topic_version`);
- the raw topic's table holds exactly what the consumer pushes for the raw topic, each at its place (`Wiring.table_rows`), and a snapshot read from it is a beginning of what was pushed (`Wiring.raw_snapshot`): of a warehousing that meets its spec, of the raw topic, and with acquisition's spec, of the vendor's records (`Wiring.raw_snapshot_topic`, `Wiring.raw_snapshot_spec`);
- the engine's topic holds what its publisher writes of the results its worker gives from the semi-clean and the clean topics (`Wiring.engine_topics`); with the engine's spec, once it is in the Lean, they are to be results that keep their rules, name only k-lines of its series and merged bars among them, and cover each k-line of its series;
- visualization's logs are what its chart gives of the topics it reads (`Wiring.visualization_chart`), without the engine of acquisition's topics alone (`Wiring.chart_without_engine`); with visualization's spec, once it is in the Lean, each is to be the messages of its topic.

Two theorems for each component besides: one that gives nothing (`Process.const`, at the least output) meets no spec, on some input; and some component meets its spec. Acquisition's and warehousing's are in the Lean: `Acquisition.Online.nothing_no_spec`, `Acquisition.Offline.nothing_no_spec` (the offline part a function, one that gives the empty list) and `Acquisition.exists_spec`, the period above 0; `Warehousing.nothing_no_spec` and `Warehousing.passing_spec`. That the online part's semi-clean topic is asked for more than its raw topic is `Acquisition.Online.Spec.semiClean_has`. In the Lean `lean/lean-toolchain` names, `Float`'s order and `isFinite` are defined through its logical model, `Float.Model`, a subtype of `UInt64`, and the core library states no law of them. So a requirement applies a rule on floats as it is, and a proof that a record keeps such a rule takes it from a record the rule was given of, never from a law: the merged bar an engine that meets its spec is to give for a k-line, once that spec is in the Lean, takes its low and its high from a pair of the k-line's prices that its `range` orders. Where a theorem needs a k-line that keeps market's rules (that the engine that gives nothing meets no spec, or that the online part's semi-clean topic or the offline part's clean data holds a bar, `Acquisition.Online.Spec.semiClean_has`, `Acquisition.Offline.Spec.clean_has`), it is stated for any such k-line, and a concrete one is shown to keep the rules by evaluation (`decide`) where the kernel evaluates the model.

`Workspaces` holds the working spaces side by side, each one a wiring makes: of one naming, no two of one signature (a field), so that no two topics of any of them have one name (a theorem); and no table is written by two of them (`Workspaces.tables_distinct`, a field: for working spaces `i` and `j`, `(space i).table = (space j).table → i = j`). What each working space gives depends on its own input logs alone (`Workspaces.system_apply`).

The general working space (`Workspace`) is the four components wired by the topics, of any data: the system one process of its input logs (`Workspace.system_apply`), its topics the least solution of its equations (`Workspace.topics_eq`, `Workspace.topics_least`), acquisition's topics what it writes from the input logs alone (`Workspace.acquisition_topics`), and a table the rows of every log pushed into it, each message at its place (`Workspace.has_tableRows`), from which a snapshot of the log is read back (`Workspace.snapshot_tableRows`). Every working space a wiring makes is one.
