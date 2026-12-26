# The least maximum of an irreducible covering set

**Juan Rusakiewicz Serna** · Independent Researcher, Spain  
[juan@rusakiewicz.com](mailto:juan@rusakiewicz.com) · [ORCID 0009-0005-3830-8689](https://orcid.org/0009-0005-3830-8689)  
Research draft M1 · 26 December 2026 · [Citation](CITATION.cff) · [Attribution and AI assistance](NOTICES.md)

This local review copy addresses the [four questions](lean/spec/1189.lean.txt) of Erdős #1189. For the minimum, §3 of [the article](paper/1189.pdf) gives a finite rule, an attaining set and the exclusion of every smaller maximum. The later chapters prove the matching formulation and cost estimates. See [the source](paper/1189.tex) and [the Lean bridge](lean/FCBridge.lean). The answer for the least maximum has a substantive algorithmic interpretation. It does not assert an elementary closed form or an efficient worst-case algorithm.

### Reading routes

- **Four answers.** Start with the article, pp. 1–8, and the theorem types in `Pinned1189`. The logarithm of the count has an asymptotic equivalent. The least maximum exists exactly for k ≥ 5 and is asymptotic to k/(1−log 2). The greatest is 3·2^(k−3). The largest reciprocal sum has logarithmic order. The construction in (iv) uses Sun's family. Attribution for earlier results and for the adapted proofs is in [NOTICES](NOTICES.md).
- **What work is saved?** Read [the measured search](paper/meter.pdf), pp. 1–4, 8 and 13–20, with [the rate supplement](paper/rate.pdf). The number of list probes, with the other stated charges, beats the count of stable winning candidates after fixed exclusions. The total including the internal counter beats a different benchmark on any single minimizing set. It can still exceed the count of all subsets of the final pool. The [filter note](paper/filters.pdf) investigates that second benchmark further.
- **What can be recovered by rereading?** The measured search, Sections 17–20, gives new paper proofs of sharp bounds on decoding lists from losing calls. Nearly all lists in this comparison lose globally. The argument does not give the same comparison restricted to winning lists whose own initial segment loses. See [decoding.tex](paper/decoding.tex).
- **Reproduction.** Follow [REPRODUCIBILITY.md](REPRODUCIBILITY.md) first for Git pins, a clean export, the original suite and both additional invocations of `leanchecker --fresh`. The original driver below runs in a **plain export**, with no `.git` directory. It covers the core checks only. The new guide distinguishes the exact files used by each local check. See also the [separate axiom audit](REPRODUCIBILITY.md#individual-axiom-dependencies). It includes paths missing from six imported root summaries. Every reachable postulate belongs to the three listed in the guide.

M1 extends the [two-paper review snapshot](https://github.com/jrusakie/erdos-1189/tree/84a75405662178ba0a20c5f1817f5676f1da5f24). That snapshot does not contain the measured search, the filter note or the new decoding bounds. No site verdict is claimed.

## The main changes since submission 92mdeh

The article opens with a short pointwise algorithm in Section 3. For each label d greater than 1 the least possible height of an irreducible set containing it, with size free, is the maximum of 12, d and the numbers (p+1)pʲ over maximal prime powers pʲ dividing d. See [HullPrice](lean/Erdos1189/HullPrice.lean). This determines the exact pool. The first-absent recursion returns a minimizing set and excludes every smaller competitor. A second derivation uses divisor matchings. The two give the same answer.

- Start with `Erdos1189.Sieved.Pruned.search k` in [JeRun](lean/Erdos1189/JeRun.lean). It returns the optional minimizing set, the total charge and the number of failed scans on lists of size at least k, grouped as `((answer,charge),failures)`. Its `minimum k` gives the optional least height. [JeAnswer](lean/Erdos1189/JeAnswer.lean) proves `returns`, `threshold`, `minimum_iff`, `minimum_fc` and `live_saving`. The first scan of each upper list, when available, rules out every child whose deletion cannot cover. [JdTravel](lean/Erdos1189/JdTravel.lean) and [JeRun](lean/Erdos1189/JeRun.lean) prove that the selected set is unchanged and the charge cannot increase. [JfBound](lean/Erdos1189/JfBound.lean) proves `failed_saving` for whole-list failures even with any fixed polynomial factor. Individual negative deletion flags on winning lists are separate.
- Run `Erdos1189.Rapid.search k` in [IeAnswer](lean/Erdos1189/IeAnswer.lean) for a pair consisting of the minimizing set and a count of the work in the recursion. `Rapid.minimum k` returns the least height, or `none` below five. `Rapid.returns` proves attainment and optimality. `Rapid.minimum_fc` relates it to the formal answer. [The scan](lean/Erdos1189/IeScan.lean) uses a product budget, contraction and projected holes. It preserves the exact answers to all the separate deletion questions. [Its proof of equality](lean/Erdos1189/IeAnswer.lean) includes the charge. The shortcut helps with small inputs. Large scans eventually need the fallback.
- [HiSearch](lean/Erdos1189/HiSearch.lean) implements the underlying rule `Sieved.search` without that shortcut. See `returns`, `threshold`, `minimum_iff` and `minimum_fc`. [HiAnswer](lean/Erdos1189/HiAnswer.lean) proves `Sieved.live_saving`. For every fixed a and q the total charge is little-o of the number of stable winning (k+q)-sets in the final pool with no winning subset of size at most a. Take q = 0 for comparison at the size being optimized. Stability requires at least p users of every occurring power of p. The charge includes fixed-list scans, admitted nodes, attempted child stabilizations that do not yield a node, initial choices of the small part and heights, all with multiplicity. For the preselection see [JaPivots](lean/Erdos1189/JaPivots.lean). This is a count of calls. Cost inside them is discussed separately in the article. The explicit estimates with growing comparison parameters are paper arguments.
- The [small examples in Lean](lean/checks/Trials.lean) include the downward step from 8 to 9. Try the Python commands below to generate certificates for these executions of the mathematical rule and check them in ordinary modular arithmetic. The tests are independent of the general proof.

### Other rules and results

- [GcAnswer](lean/Erdos1189/GcAnswer.lean) is the runnable version of the matching variant. `Fixed.Gc.run k` returns the minimizing set and `Fixed.Gc.minimum k` its height, with `none` for k below five. `run_eq` proves that both procedures select exactly the same optional set. `minimum_iff` and `minimum_fc` give its meaning and its link to the answer slot. The proof of [test_eq](lean/Erdos1189/GcScan.lean) allows different marks on every row for each different deletion. For small examples see [Trials](lean/checks/Trials.lean). They are executable regressions and are outside the mathematical proof.
- [FqAnswer](lean/Erdos1189/FqAnswer.lean) gives the extensional rule with counters `Fixed.execute` and an option-valued result `Fixed.value`. See `optimum`, `value_iff`, `threshold_iff` and `value_fc`. [The scan](lean/Erdos1189/FqResult.lean) reports the full list and all single deletions, allowing arbitrary reassignments. [Normalization](lean/Erdos1189/FnSeparate.lean) and [the generator](lean/Erdos1189/FqSafe.lean) avoid lists of error positions. A preliminary check on the whole input limits when deletion flags are needed.
- `Fixed.joint_saving` bounds all calls to matching plus **all fixed lists scanned**, including repetitions at all heights up to the first success. If N is the size of the final pool, this cost is little-o of binomial(N−q,k) for each fixed q. [FqScope](lean/Erdos1189/FqScope.lean) bounds distinct supports inside scans, with prefixes and deletions. [FqMasks](lean/Erdos1189/FqMasks.lean) and [FqHits](lean/Erdos1189/FqHits.lean) study flags and hits separately. [FrLiteral](lean/Erdos1189/FrLiteral.lean) explains a remaining cost. The logarithm of the number of mark visits in the specified full traversal is k log k − Θ(k log log k). The paper accounts for bit operations and polynomial space. The visits can still be prohibitively expensive.
- [ShellCached](lean/Erdos1189/ShellCached.lean) pairs the support with the number of calls to the optimization routine. [ShellFinal](lean/Erdos1189/ShellFinal.lean) proves that over **all** heights the number of calls is little-o of the number of k-subsets of the final pool even after deleting any fixed number of its labels. [ShellComplete](lean/Erdos1189/ShellComplete.lean) compares with labels of actual irreducible families. The calls can be expensive. The article separates this result from the total bit cost.
- [DaAnswer](lean/Erdos1189/DaAnswer.lean) proves m(k) ∼ k/(1−log 2) and the density of every minimizer. Start with [DmSaturation](lean/Erdos1189/DmSaturation.lean) for the finite interval required at each power scale. [DaRealize](lean/Erdos1189/DaRealize.lean) constructs the interval using [DcCritical](lean/Erdos1189/DcCritical.lean) for arbitrary reassignments. The exact rule takes neither the asymptotic constant nor an unknown starting threshold as input.
- [DcAnchors](lean/Erdos1189/DcAnchors.lean) adds a finite strengthening of the marker construction after the article. Its theorem `Dense.Dc.Data.Sound.anchor_critical` allows the gate and marker-only rows to read just two distinguished markers per cycle. The terminals of one type must collectively read every marker. Both original and reduced plans allow arbitrary new marks. The theorem uses the finite hypotheses `Data.Sound`. Any additional quantitative estimates based on this change require a separate argument.
- [RotationAnswer](lean/Erdos1189/RotationAnswer.lean) and the related proofs give a separate algebraic solution. Its width may be large. The uniform time bound uses arithmetic cuts and disjoint partitions.

## Supplement on the cost of the same search

Read [the supplement](paper/rate.pdf) or its [source](paper/rate.tex). Section 12 gives the route through Lean, starting at [KzProof](lean/Erdos1189/KzProof.lean) and [KzAnswer](lean/Erdos1189/KzAnswer.lean). This rate result concerns the same executable searches, specifications and external bridge as the original article. The supplementary library has its own proofs and is imported by the main target.

- `Erdos1189.Sieved.Rate.realize` supplies the entire interval of sizes using the finite selector in [KcCritical](lean/Erdos1189/KcCritical.lean), the uniform estimates in [KmSupply](lean/Erdos1189/KmSupply.lean), the arithmetic in [KlFinish](lean/Erdos1189/KlFinish.lean) and their assembly in [KaHeight](lean/Erdos1189/KaHeight.lean).
- `Rate.rate` gives a common positive exponent for the relative error of the least maximum and the excess of the exact pool. The larger explicit exponent 1/20000 is a paper result.
- `Rate.winning` and `Rate.pruned` compare the actual charges with the count of stable winning sets of size k+q having no winning subset of size at most a. Any fixed power of the logarithm is allowed on the charge. The parameters a and q are fixed independently of k. The search uses neither.
- `Rate.exterior` includes any fixed polynomial weight on the wide and exceptional families as well as preprocessing. The proof in Section 11 uses that allowance for the full cost in bits outside the fixed-list scans. It also gives a variant with a shorter front. The data structures, bit counts and shorter-front variant are paper arguments. Testing coverage on the large lists can dominate the time.

Three additional negative controls deliberately demand every positive exponent, move the scale factor inside the eventual quantifier and give the entire charge an unwarranted polynomial weight. Each must give a type mismatch at the consumer. These checks test the interfaces. A rejection alone makes no claim that the altered proposition is mathematically false.

## One execution, with costs inside the scans

The latest [companion](paper/meter.pdf) gives a self-contained description of the traversal and points to the exact estimates it uses. Start with pages 1–4, 8 and 13–20. The proofs used for the estimates are in the [original article of this revision](paper/1189.pdf), the [rate supplement](paper/rate.pdf) and the companion. All three are needed for the full paper argument. The separate [note on local filters](paper/filters.pdf) strengthens a comparison on paper. Corresponding sources are [meter.tex](paper/meter.tex), [1189.tex](paper/1189.tex), [rate.tex](paper/rate.tex) and [filters.tex](paper/filters.tex).

- Read [LcSearch](lean/Erdos1189/LcSearch.lean) for `Erdos1189.Sieved.Meter.search k`. It returns `(((answer,J),E),T)`. Dropping T gives precisely the selected set and two charges of `Sieved.Pruned.search`. The measured version uses the complete scan even on small inputs. Use the shortcut in `Pruned` for small examples if the extra counter is unnecessary.
- [LcAnswer](lean/Erdos1189/LcAnswer.lean) proves `Meter.joint`. It bounds J and E as above, and proves both a lower bound for T and an upper bound for J + T, all for the same execution. T charges the actual choice trees with repetitions, the first failure of a guard and an upper allowance per requested sweep. It does not measure a Lean compiler's runtime. The logarithm of J + T is k log k − Θ(k log log k). In particular J + T eventually **exceeds** the number of subsets of the final pool. The comparisons use different denominators.
- [LsCompare](lean/Erdos1189/LsCompare.lean), [LsClean](lean/Erdos1189/LsClean.lean) and [LzAnswer](lean/Erdos1189/LzAnswer.lean) compare J + T with representatives of the placements of any one minimizer after ruling out containment between two marked classes. Even many-to-one maps preserving each congruence are allowed. The retained placements can leave holes. The stronger local tests and obstruction to full privacy in the note on filters are paper results.
- Read [LvCalls](lean/Erdos1189/LvCalls.lean), [LwSeen](lean/Erdos1189/LwSeen.lean), [LuMasks](lean/Erdos1189/LuMasks.lean) and [LuAnswer](lean/Erdos1189/LuAnswer.lean) alongside Sections 13–15 of the companion. A new inspection of **all** hits at a single point can implicitly recover every stable k-set with losing front. Section 13 gives the argument on paper. The point routine itself stops at two hits. The bound in `Census.saving` includes all the corresponding large stable complements, and even all large stable subsets from winning calls. The proof-only record of calls, the two-hit sets, the candidate counts and the collections of placements used for comparison are absent from the execution.
- After the build, the Lean query on page 16 of the companion runs in the `lean` directory. For a separate arithmetic check use `python3 -I -B paper/five.py` from the package root. The hand count predicts 17, 0 and 423285 for k = 5. The Lean regression suite evaluates the function itself. Four extra negative controls target the charge being bounded, multiplicity, the distinction between necessary and sufficient conditions on a placement, and full versus recorded hits.


## How to read the proofs

1. Read the definition of `IsIrreducibleCoveringSet` in [Simpson.lean](lean/Erdos1189/Simpson.lean). A winning support must survive the test against **all** assignments on every proper subfamily.
2. In [Decision.lean](lean/Erdos1189/Decision.lean), `erdos_1189.parts.ii.answer` uses `Transport.hallValue`. Its result has an `IsLeast` proof and the other extremum an `IsGreatest` proof on the same set. The natural-number slot is total. Below five the hypothesis of (ii) fails and the option-valued rule returns `none`.
3. The matching formula learns generators via cardinality-bounded tests on pools of labels. It turns every degree into a union of families of images of divisor matchings. A maximum of order statistics gives the threshold in a component. Minimizing the threshold gives the exact answer. Start in [Minimax](lean/Erdos1189/Minimax.lean), [Components](lean/Erdos1189/Components.lean), [Bottleneck](lean/Erdos1189/Bottleneck.lean) and [Accumulate](lean/Erdos1189/Accumulate.lean). See `Transport.greedy_deficit` for simultaneous prefix optima. These results have no table of small minima as an input.
4. `Transport.Direct.answers` gives an alternative evaluator learning only shorter winners, an optimal support and the dual level. `Transport.Direct.checked` gives a pair of executable checks with no input catalogue. See [Resolve](lean/Erdos1189/Resolve.lean). The alternative in [BinValue](lean/Erdos1189/BinValue.lean), `Transport.Split.returns`, dispenses with the list of certificates. See [BinCost](lean/Erdos1189/BinCost.lean) for `Transport.Split.savings`. [ClearValue](lean/Erdos1189/ClearValue.lean) uses a second disjoint partition. The time and polynomial-space analyses of the streaming implementations are on paper. Lean proves an integer bound for the total placement charge.
5. `Transport.hall_strategies` relates the first rule to divisor descent. `Transport.accept_value` gives a two-sided certificate criterion at adjacent heights. `Small.values` proves the first five minima, including the drop at nine. `Erdos1189.minimum_theta` is a separate theorem. It uses a construction at every sufficiently large cardinality. The article explains the difference between the exact rule, its bound on states and the bit-cost analysis.
6. [FCBridge.lean](lean/FCBridge.lean) provides the four statements and the three variants in namespace `Pinned1189`. Look for `parts.i` in [Equivalent](lean/Erdos1189/Equivalent.lean) for the leading asymptotic of the logarithm. See [RefinedEstimate](lean/Erdos1189/RefinedEstimate.lean) and [SecondOrder](lean/Erdos1189/SecondOrder.lean) for the refined error and the explicit coefficient of k in the logarithm relative to J. For the ordering and allocation arguments see [Timeline](lean/Erdos1189/Timeline.lean) and [ChargeRows](lean/Erdos1189/ChargeRows.lean). The auxiliary catalogue and its size bound have a different purpose from finding the least height. See [OutputSize](lean/Erdos1189/OutputSize.lean).

## Reproduce the core checks

Use a fresh plain extraction as explained above. Use Python 3.10+ without optimization, Git, an Elan setup with the ordinary Lean and Lake proxies, and Cargo with Rust. The recorded test platform used Python 3.12.16 and Cargo and Rust 1.100.1 on Darwin arm64. Both Lean toolchains must be available. The project versions are `leanprover/lean4:v4.34.1` (proofs) and `leanprover/lean4:v4.36.0` (separate upstream comparison). Git revisions, Lake versions and manifests are checked. Python code uses only the standard library. The checker uses one Lean thread and one Cargo job. Keep both output directories outside the distribution, initially absent and disjoint. Never combine this with an earlier build directory.

```sh
python3 -I -B verify.py --inputs
```

This first command checks source hashes and specifications only. A run of the core suite with previously populated dependencies has the following form. Replace the three absolute dependency paths.

```sh
python3 -I -B verify.py --offline \
  --proof-packages /absolute/proof/.lake/packages \
  --spec-packages /absolute/comparison/.lake/packages \
  --checkers /absolute/checker-sources \
  ../evidence-1189 ../scratch-1189
```

Each seed is a **packages directory**, populated with the clean Git checkouts at the commits in the corresponding `lake-manifest.json` and compiled dependency caches for that toolchain and platform. The second includes `formal_conjectures`. The driver makes private copies, uses APFS clones when possible and sets aside any cached upstream problem object. The seed directories remain unchanged. The proof library and both comparison targets start without project objects. The checker source directory contains standalone Git repositories `lean4export` and `nanoda_lib` with the objects pinned in [pins.py](lean/checks/pins.py). Cargo's cache must already contain the locked crates. This is the mode used for the recorded clean proof build. Dependency caches remain a trust assumption at import time. The fresh logical replay and export are intended to test that assumption separately.

A convenience mode for a reader with network access is also provided.

```sh
python3 -I -B verify.py ../evidence-1189 ../scratch-1189
```

This mode obtains missing Git trees by commit, can request Mathlib caches and allows the pinned Rust dependencies to be downloaded. It requires external services and was not used for the reported local core run. As with any software build, inspect source and dependency revisions before running. Allow space for both dependency trees, Cargo, a large NDJSON export, and scratch data. On a non-cloning file system, the two full dependency copies can dominate disk use.

### Interpreting a run

Require exit zero, the last line `ALL CHECKS PASSED ...` and the newly created `verified.json` in the evidence directory. A successful Lake build alone is a smaller check. Keep `steps.jsonl` and the logs for diagnosis. The `certificates` field in `verified.json` gives the SHA-256 digests of the finite examples. Some individual subprocesses deliberately reject altered data. A failure at the wrong stage or a different diagnostic is not accepted. The package digest detects accidental edits. Someone who changes both payload and checksums can bypass that protection. Compare the archive hash with one obtained from a trusted source.

The core driver performs the following checks, in order.

- Check exactly the distributed files, the module import graph of the local Lean library, the pinned list of roots and generated specification bridges. The upstream `lean/spec/1189.lean.txt` is an unmodified problem file and contains open proofs. Only the separate comparison imports an upstream module with open proofs.
- Force a new build, compare actual objects with the source module set, collect transitive axioms for each root, inventory local declarations and explicitly reject inadmissible dependencies. The only permitted postulates are `propext`, `Classical.choice` and `Quot.sound`. Compiler-generated unsafe recursion auxiliaries are inventoried separately and must be absent from the logical dependency graph. Twenty-one auxiliary equation lemmas occur in more than one project module. The inventory records all occurrences, checks identical theorem types and proof terms with binder annotations, and pins the exact name and module pairs. No repeated root is allowed.
- Require the expected type failures at all eighteen altered statements or definitions. Replay each project module with `leanchecker`. Reject empty, truncated, duplicated and altered logs in the corresponding controls.
- Check dependencies of the evaluators separately from those of the proofs about them. In particular [GoodPrime](lean/Erdos1189/GoodPrime.lean) proves primality even on the default branch. The field instances can be obtained without Bertrand. The proof of the required interval still uses Bertrand. A proof of optimality can use least-element reasoning, while the actual functions tested for `Nat.find` must have no path to it.
- Run the finite Python regressions and compare the external Lean types with the formal source in a second project. This external comparison expects the upstream placeholders. It never uses the upstream proof terms to prove the local answers.
- Recheck the reachable declarations from an empty Lean environment, trace dependencies in both directions and test a change of type and an incorrect argument in the proof of (ii). The graph records roles for references in declarations. See `graph/paths.json` and the compressed node and edge lists.
- Build lean4export and Nanoda at their specified revisions. Use Lean 4.34.1 to read the project objects. Compare the exported inventory with the graph by declaration name, kind and universe parameter count. Require Nanoda to check the full export and reject each of two targeted mutations. The exporter's standard error is expected to be empty. Its NDJSON output must be nonempty and match inventory, version and digest checks. Exporter correctness and the connection between the mathematics and the formal definitions remain subjects for review.

## Small runs

Run these commands from the distribution root. Use a new path for the example output. All these computations are outside the kernel proof.

```sh
python3 -B python/sieved.py 9 --pruned
python3 -B python/check_sieved.py ../sieved-1189.json
python3 -I -B python/verify_sieved.py ../sieved-1189.json
```

The first command should report height 30, charge 89 and two failed large scans. Omit `--pruned` to get the previous charge of 95. The second runs the examples 6, 8 and 9 and writes the lists and witnesses. The third checks the choices at every height, all 59 admitted nodes of the original runs, the 53 nodes after pruning and every flag of 77 distinct scans. It verifies 346 positive witnesses and excludes 411 distinct losing lists using the fibers over 12. It does not import the search or the digit reduction. The bound 36 belongs only to this reader for the examples. The search accepts any natural input, subject to resource limits.

Other algorithms can be tried separately.

```sh
python3 -B python/minimax.py 6 --detail
python3 -B python/direct.py 6 --json
python3 -B python/stream.py 6 --json
python3 -B python/stream.py 7 --consecutive --json
python3 -B python/peel.py 2 3 4 6 12
python3 -B python/check_peel.py
python3 -B python/fixed.py 6
python3 -B python/check_fixed.py
```

The first command returns 24 and reports the matching components. The second finds an optimal witness and exclusions by another route, in one run at ceiling 28. The third uses binary subdivision and streams points of the period. Add `--greedy` for the alternative partition. The fourth uses the exact pool and consecutive heights for k = 7. It makes 41 optimization calls in total and returns 36. The fifth contracts digits and lifts marks for the divisors of 12. Failure of the contraction test outside the equality case does not imply reducibility. The last two commands demonstrate the fixed-list rule and its independent checks. At height 24, all labels except 2 can be dropped individually from the seven-label pool, with new marks if needed. The program drops 3 and returns the irreducible list (2,4,6,8,12,24). It streams placements, reuses matching witnesses, tries local marks on their witnessing side, and permits early stopping inside a scan. The implementations are meant for small instances. The mathematical running-time bounds do not predict resource use of the scripts on a given machine.

To rebuild the article with Tectonic, use `cd paper` and `tectonic 1189.tex` in a separate copy. Use the same command with `rate.tex`, `filters.tex` and `meter.tex` for the three accompanying texts. A fresh PDF need not have the same binary hash. The file `SHA256SUMS` describes this exact distribution. For the precise PDF options see [the guide](REPRODUCIBILITY.md).

