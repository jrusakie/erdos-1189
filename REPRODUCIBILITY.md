# Reproducing the proofs of Erdős #1189

Research draft M1 · Juan Rusakiewicz Serna · 26 December 2026

This draft separates four operations. A Git and SHA-256 check binds the caller's requested inputs to a fresh export. A clean proof build and the core suite verify the statements in the Lean project. Two extra invocations of `leanchecker --fresh` check the imported environments of `Erdos1189` and `FCBridge` separately. A supplementary audit computes transitive axiom dependencies without reusing imported summaries. Mathematical arguments marked as paper results require separate scrutiny. Nothing in the scripts determines the editorial judgment of a review site.

## 1. Select the version before running anything

Use the full commit, tree and SHA-256 of `SHA256SUMS` from the **separate identity record** supplied with the local bundle. For a future public review use the three values stated independently by the submitter. A file cannot contain the ID of the very commit that includes it without introducing a circular dependency. Recomputing values solely from a checkout tells you what you have, which may differ from the requested revision.

Use a clean Linux x86-64 or macOS arm64 host with Git, Bash, unoptimized Python 3.10 or later, Elan's ordinary Lean and Lake proxies, Rust and Cargo, plus the system build tools. Use a user account without secrets, hooks or custom toolchain overrides. Audit the selected sources before executing them. Work with a fresh checkout. No credentials or write permissions to a hosting service are required by the local checker. In the examples below replace all three shell variables with the independently supplied lower-case hexadecimal strings. Use a new directory outside the checkout for each output.

```sh
set -eu
C='replace-with-40-hex-commit'
T='replace-with-40-hex-tree'
M='replace-with-64-hex-manifest-digest'
git clone --no-checkout ./1189-M1.bundle review-1189
cd review-1189
git checkout --detach "$C"
test "$(git rev-parse HEAD)" = "$C"
test "$(git rev-parse 'HEAD^{tree}')" = "$T"
test -z "$(git status --porcelain --ignored --untracked-files=all)"
test ! -e lean/.lake
test ! -e lean/spec/official/.lake
printf '%s  SHA256SUMS\n' "$M" | shasum -a 256 -c -
shasum -a 256 -c SHA256SUMS
```

On Linux `sha256sum -c` works in place of `shasum -a 256 -c`. A Git clone of the same commit also works. The local bundle has no repository history before M1. Its identity is independent of the earlier public [review copy](https://github.com/jrusakie/erdos-1189/tree/84a75405662178ba0a20c5f1817f5676f1da5f24). The name of a branch is insufficient to identify either revision.

A fast preliminary audit requires only Git and Python. It uses no proof objects and does not download the dependencies.

```sh
python3 -I -B tools/reproduce.py --inputs-only \
  --commit "$C" --tree "$T" --manifest "$M" --output ../inputs-1189
python3 -I -B tools/report.py ../inputs-1189/reports
(cd ../inputs-1189/reports && shasum -a 256 -c EVIDENCE.sha256)
```

Expected status is `INPUTS ONLY`. The driver checks Git HEAD and the tree, reads every regular blob from Git, compares the checkout byte for byte and creates an isolated plain export. It rejects a dirty tree, links, previously built problem objects and either initial Lake directory. There are 1,233 files, including `SHA256SUMS` itself. It checks all 1,232 listed digests, the source graph, specification and root inventory. The independent starting values remain important even with this test.

## 2. Run the full suite

The online path uses pinned Git trees, the **official Mathlib cache** through `lake exe cache get` in both projects and the locked Cargo dependencies. These are external inputs. There is no restoration of project build state from earlier CI runs. The strictly local mode is described below.

```sh
elan toolchain install "$(cat lean/lean-toolchain)"
elan toolchain install "$(cat lean/spec/official/lean-toolchain)"
export RUSTUP_TOOLCHAIN=1.100.1
rustc --version
cargo --version
python3 -I -B tools/reproduce.py \
  --commit "$C" --tree "$T" --manifest "$M" --output ../run-1189
python3 -I -B tools/report.py ../run-1189/reports --require-full
(cd ../run-1189/reports && shasum -a 256 -c EVIDENCE.sha256)
```

If using rustup, make sure the stated release is installed first. For an offline run using pre-positioned **external** dependencies, replace only the `reproduce.py` command and use the same reporting step. Set the three directories as described in [README](README.md). Local Cargo must have the crates in its registry cache. Each project needs its own compatible dependency tree and its own Lean toolchain.

```sh
python3 -I -B tools/reproduce.py \
  --commit "$C" --tree "$T" --manifest "$M" --output ../run-1189 \
  --offline --proof-packages /absolute/proof/.lake/packages \
  --spec-packages /absolute/comparison/.lake/packages \
  --checkers /absolute/checker-sources
```

Use `--offline` only with all three paths. Private copies are made, the Git pins are checked and a seeded object of the upstream problem is set aside. The project build and both targets of the external comparison must be built afresh. Offline mode designates supplied dependencies and Cargo's offline setting. It does not impose a network sandbox. Both modes use one Lean thread and one Cargo job. The output directories contain an exported tree, scratch files, private cache locations and `reports/`. Keep them separate from every checkout. Never start over in the same output directory.

Require all commands to succeed. The last report must say `COMPLETE`. Inspect the newly created `core/verified.json` and `cli/verified-fresh.json` and check their manifest hashes against the requested value. An absent, truncated or unsuccessful report fails the full check. The report generator writes a new index exactly once. Logs of failed commands should be retained and diagnosed. Running only `verify.py --inputs` or only the project build cannot establish the conclusions below.

### Using a plain ZIP

A plain extraction has no Git identity on its own. Check the ZIP and the manifest against the separate record, then run `python3 -I -B tools/continuity.py .` and `python3 -I -B verify.py --inputs` from the plain root. Run the core suite as in [README](README.md), keeping all logs and scratch outside. To add the sample and the CLI replays to that same completed extraction, use the commands below, with `M` set to the selected manifest digest. In the sample, `ROOT` is the plain directory and the evidence directories are siblings of it. The last two commands add the independent axiom audit.

```sh
set -eu
ROOT=$PWD
export LEAN_NUM_THREADS=1
test ! -e ../Inspect1189.lean && test ! -L ../Inspect1189.lean || exit 1
cp tools/inspect.lean.txt ../Inspect1189.lean
(cd lean && lake --no-ansi --no-cache env lean -j1 "$ROOT/../Inspect1189.lean")
python3 -I -B tools/replay.py "$ROOT" ../evidence-1189 ../cli-1189 \
  --manifest "$M" --archive ../1189-M1.zip
test ! -e ../LocalAssumptions1189.lean && test ! -L ../LocalAssumptions1189.lean || exit 1
cp tools/assumptions.lean.txt ../LocalAssumptions1189.lean
mkdir ../audit-1189
(cd lean && lake --no-ansi --no-cache env lean -j1 "$ROOT/../LocalAssumptions1189.lean") \
  > ../audit-1189/assumptions.log
python3 -I -B tools/closure.py ../evidence-1189 ../cli-1189 \
  ../audit-1189/assumptions.log ../audit-1189/closure
```

Choose a fresh name for the sample file if needed. The last command must report `GRAPH CONSISTENT`. The pinned Git driver also compares the object digests again after this step and issues the consolidated report. The ordinary driver checks the entire plain distribution and therefore expects no Git database inside it. The Git driver handles this by exporting first. The additional replay reuses exactly the freshly built objects and rechecks them. It does not trigger a second compilation.

## 3. Pinned dependencies and toolchain boundaries

The Lean and Lake version strings, including the Lean source commit, are checked by [pins.py](lean/checks/pins.py). The development and reference projects are separate. Do not copy objects from one toolchain into the other.

| Project | Lean | Lean commit | Lake |
|---|---|---|---|
| Proof and local bridge | 4.34.1 | `5045d0056413266e57c625dcd7c365b10e377c52` | `5.0.0-src+5045d00` |
| Upstream comparison | 4.36.0 | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` | `5.0.0-src+611c117` |

The [proof manifest](lean/lake-manifest.json) and [comparison manifest](lean/spec/official/lake-manifest.json) specify URLs and full Git revisions. The [input checks](lean/checks/audit.py) pin both manifests by SHA-256. For every package the driver checks the origin URL, HEAD and working-tree status and records the observed Git tree. The dependency columns below are separate even where revisions coincide.

| Dependency | Proof | Upstream comparison |
|---|---|---|
| aesop | `355695d523e41d0554926416cba2a2b3544fbbc9` | `66ff77cf0c4c898799e4b94d14db55f7a02d0c5a` |
| batteries | `f2effa3d803fda822b1f97b806c47cf2adfbcbc2` | `b4b25a3886a16daacaf6615c2eea7170a6e8f458` |
| Cli | `e92c9f15fdfacc8536f31cfb3b7ad26c3c8cd204` | `50810f72af7618bee62fe9800dc26e806c188703` |
| formal_conjectures | — | `e67fd72ee1f47cc0f1056536be90f642ba124d55` |
| importGraph | `e928b72544873815af278d38681b31c0293588e3` | `8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0` |
| LeanSearchClient | `ddf04cf3949fa556442341e87d47f9f6e6074707` | `4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9` |
| mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| plausible | `118aa17ee84656b8bd727fef7c458ee8c833385c` | `054b228ce0ac61d767c6e71ba73a24728f191b72` |
| proofwidgets | `106ff4fafc74ef4ac99d81dbf3ab399118f497a5` | `2f0f3520daeac2d9310ff25b7a877a0e5cdaa203` |
| Qq | `6a489d9af5d0c47e5b259e2e8bcdfc1811b5a259` | `ff055a2fcc835935e0ae607339b455a5f5896b4b` |
| TauCeti | — | `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` |

- [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) is built locally with the **proof** toolchain. The verifier replaces the exporter's toolchain selector in its scratch checkout and compares the effective Lean version. The recorded export uses format 3.1.0.
- [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) is built from source with `cargo build --release --locked -j 1`. The pinned checkout supplies `Cargo.lock`. Check its digest before and after the build. The expected digest is `b5e760944612c80f23247460dbbdfc76974274644e15aed2689652877f4ee8f2`.
- The recorded platform is Darwin 27.2.0 arm64 with Git 2.56.0, Python 3.12.16 and Cargo and Rust 1.100.1. The proof drivers require Python 3.10+ and use its standard library. The core suite records Git, Python, Cargo and Rust versions. It does not impose these exact host versions. The proposed Linux job selects Rust 1.100.1 and Elan 4.5.0, verifies the installer archive by SHA-256, records the actual versions and checks its Rust selection. The hosted base image and its system libraries can change.

### Where trust enters

The dependency check verifies source identities. An ignored cache file in a dependency checkout can differ from a rebuild of that source. Kernel replays, the axiom audit and an independent checker address different consequences of that assumption. Neither the operating system, the toolchain bootstrap, the export translation nor human interpretation is certified by the SHA-256 lists. The replay verifies logical content on the stated inputs. It does not prove a correspondence theorem for the compiler or exporter.

## 4. What to inspect

| Evidence below `reports/` | Obligation | Detail |
|---|---|---|
| `checkout.json`, `git-blobs.tsv`, `sources.sha256`, `lean.sha256`, `continuity.json` | Selection | Compare requested and observed commit, tree and manifest. Check that the input and export started clean. |
| `environment.json`, `outer.jsonl`, `status.json` | Execution | Mode, machine, limits where visible, wall time, free disk, exit and log digests. |
| `core/proof-versions.json`, `core/official-versions.json`, `core/tools.json`, `core/binaries.json` | Tools and packages | Compare all revisions and paths. Expect two official Mathlib cache steps for online mode. |
| `core/build.log`, `core/objects.json`, `core/origins.log` | Clean proof build | Every one of the 1,074 project modules must have one `Built` line, one main `.olean` digest and its prescribed path. Count project names separately from Lake's total jobs. |
| `core/compare.log`, `core/official-origins.log`, `core/official.json` | Statement comparison | Require actual builds and prescribed paths of the upstream 1189 module and `Compare`. Check the expected upstream placeholders and the independent equivalences. |
| `core/axioms.log`, `core/inventory.log`, `core/audit.json` | Imported summaries | 8,329 pinned roots, 17,132 local names, 17,155 occurrences, 173 compiler-only names. The 21 repeated equation names have 44 pinned name-module pairs with identical types and terms. |
| `core/leanchecker.log` | Ordinary replay | A separate entry for each project module. No missing or duplicated name. |
| `core/fresh.log`, `core/graph/` | Reachable closure | Replay the dependency closure, record references and reverse dependencies, check required and forbidden paths and reject targeted changes to (ii). |
| `core/export.json`, `core/nanoda.names.gz`, `core/nanoda.pp` and `core/nanoda-*.log` | Independent implementation | Compare declaration name, kind and universe arity. Require an accepted unmodified export and two rejections. |
| `core/negative.log`, `core/trials.log`, `core/verified.json` | Tests | Require 18 specified type mismatches at consumers, 24 Lean trials, 21 Python drivers and 16 certificate digests. |
| `example.log` | User query | Inspect [the exact query](tools/inspect.lean.txt) and the optimizing sets for k = 9 and k = 5. |
| `cli/before.json`, `cli/Erdos1189.json`, `cli/FCBridge.json` and the two corresponding logs | Full-import checks | Each process must print its own exact `--fresh` marker and exit 0. Check the selected executable and its SHA-256. |
| `cli/verified-fresh.json` | Binding | Exact list of rebuilt names, core evidence digests, process records, object count and identity before, between and after the two runs. |
| `assumptions.log`, `closure/graph.json`, `closure/roots.tsv`, `closure/local.tsv` and `closure/differences.json` | Axiom paths | Transitive checks of the individual assumptions, all differences printed with witnesses. |
| `after.json` | Final object comparison | All project objects and all four external object files still agree. |
| `REPORT.md`, `report.json`, `EVIDENCE.sha256` | Review index | An index of the generated evidence. Verify it separately and retain the original logs. |

### Why several replays?

1. The ordinary command, `lake --no-ansi --no-cache env leanchecker -v Erdos1189 FCBridge`, replays new declarations in each file relative to its imports. This tests each local module and permits checking the name list.
2. [Fresh.lean](lean/checks/Fresh.lean) starts at [the root inventory](lean/checks/roots.tsv), explicitly rejects unsafe and partial dependencies, limits postulates and replays its reachable map in an empty Lean kernel environment. It records 88,696 declarations and 3,787,037 labelled references. The only logical axioms allowed are `propext`, `Classical.choice` and `Quot.sound`. Compiler-only auxiliaries are inventoried separately. [The graph checks](lean/checks/graph.py) distinguish dependencies of a computed value from dependencies of the correctness proofs.
3. [The additional runner](tools/replay.py) obtains the effective search paths from Lake and calls the matching toolchain binary directly. It runs `leanchecker -v --fresh Erdos1189` and then `leanchecker -v --fresh FCBridge`, one process at a time. Each constructs an empty environment for the imported constant map, including dependencies beyond the pinned closure. This is a broader input check using the same Lean kernel. [LeanChecker](https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/LeanChecker.lean) has a one-root rule in this mode. [Lean.Replay](https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/Lean/Replay.lean) skips unsafe and partial constants and admits axiom declarations. The CLI has no printed declaration count. Do not assign the closure count to either CLI check or use these exits as an axiom audit.
4. [The Nanoda check](lean/checks/external.py) uses a separate kernel implementation on the export of the pinned closure. The expected diagnostic on each corrupt export is a specific failed definitional equality, with exit 101. The driver also checks the unchanged original and checker hashes. The exporter's diagnostic log should be empty while its NDJSON output must be nonempty and pass the inventory checks. Acceptance of an export alone cannot establish that the submitted source is the intended statement.

### Individual axiom dependencies

Use `closure/roots.tsv` for the 8,329 selected names and `closure/local.tsv` for the full local inventory. Each sorted line is a name, a tab, a comma-separated sorted list and LF. An empty list means no path in the stated relation. These are **syntactic dependencies**. Existence of a path does not show that an assumption is logically indispensable. The permission list remains `propext`, `Classical.choice` and `Quot.sound`.

The imported summaries in `core/axioms.log` and `core/inventory.log` are retained as printed. Equating every such summary with transitive reachability would be incorrect. In the measured run the two disagree on 13 local names. Six are pinned roots. The latter consist of `Dense.Dc.Data.Admissible`, `Dense.Good`, `Dense.Kc.Extend`, `Dense.Kc.Shared`, `Dense.Kl.Input` and `Dense.Kl.Contract` under `Erdos1189`. Each has a path to `Classical.choice` through a constructor. No answer theorem is among them. For instance, `Dense.Good` leads to `Dense.Good.mk`, then to `Finset.instSetLike`, its first proof field, `Multiset.Nodup.ext`, `List.perm_ext_iff_of_nodup`, `Classical.propDecidable` and `Classical.choice`. All six paths survive when we drop the extra recursor, group, rule and literal edges of the replay graph.

[Lean's collector in this toolchain](https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/Lean/Util/CollectAxioms.lean) consults precomputed summaries of imported declarations. During export an empty temporary entry breaks a cycle. If a constructor is visited first, its inductive can receive a summary before that constructor has been completed. This is a plausible explanation. There is no reconstruction here of the original order of internal collector calls. The paths themselves can be checked without this explanation.

1. [LocalAssumptions1189](tools/assumptions.lean.txt) reads the same kernel environment. It builds reverse edges for types, bodies including opaque bodies and inductive constructors, with quotient primitives terminal. It starts with 16,959 local names and rejects unsafe or partial dependencies there. It then inventories the 173 compiler auxiliaries separately. A search from each of the three postulates reaches a fixed point even in cycles. Only then are cached summaries consulted, to emit a path for every omission.
2. [The Python reader](tools/closure.py) repeats that computation on the recorded structural edges for the 14,127 local declarations in the proof closure. It also contracts all strongly connected components of the **full** graph and propagates the postulate sets backwards. On these 14,127 names all three traversals agree. The other 3,005 local declarations are covered by the separate Lean traversal. They are outside the root-based graph and its Nanoda check.
3. In the measured inventory the additional cases are four projection theorems and three constructors. In total 11 paths add choice, two add propositional extensionality and two add quotient soundness. All 15 paths are checked edge by edge. Of the 8,329 roots, 7,843 reach all three, 290 reach only `propext` and `Quot.sound`, 66 only `propext`, two only `Quot.sound` and 128 none. The full tables are pinned independently of how complete the printed summaries are. The checker rejects an unlisted difference, a new axiom, a stale table or an invalid path.
4. The Python check also verifies every required witness and all 9,203 exclusions, including 56 for `Nat.find`. It checks the closure sizes and the reverse index for the 295 designated sources. This step uses no new kernel replay. The accepted or rejected declarations remain subject to the separate checks above.

### Formal Conjectures

The [retained problem file](lean/spec/1189.lean.txt) has SHA-256 `8f84fd162a92a990c2d6cc564481a95e86dd31ec5ebc853a63770897a1cbb2c3`. See the [original](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/1189.lean) and [comparison](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/ErdosProblems/1189.lean) revisions. The local [bridge](lean/FCBridge.lean) fills seven proofs, checks seven definitions and identifies the two previously open value functions. The [comparison project](lean/spec/official/Compare.lean) checks the source definitions and types with the two unknown values abstracted. The seven upstream open proofs have expected `sorryAx` dependencies and serve as controls. Their terms are excluded from the local proof project. There is no cross-version object import.

For (ii) read `Pinned1189.erdos_1189.parts.ii` with its existence premise. Its pair is an `IsLeast` and an `IsGreatest` on the same set. A fresh residue assignment is allowed after every deletion. The executable option has empty output for k below five. For the connection to the exact recurrence, inspect `Meter.minimum_fc` and `Meter.returns`, together with [the consumer tests](lean/checks/negative.py). For the limits of the comparison with exhaustive search see [the companion](paper/meter.pdf), especially Sections 13–20.

## 5. Provenance of this draft

There are distinct scopes of evidence.

| Version | SHA-256 of archive | Scope |
|---|---|---|
| First checked version | `9f56c61095160fbc5d1a9fd4aca604c3a03ab8c735965a9f81b5718dd63a215a` | 930 modules, 7,553 roots, closure of 86,966 declarations. |
| Two-paper version | `aaea13aede598347d81868462cd9833ceefbb6c66ffa244dcc69a2274995891d` | 1,023 modules, 8,101 roots, closure of 88,281 declarations. This is the ZIP in the earlier review snapshot. |
| Measured version | `3be069c6b18d3e19c516b4d2e02e1a4c1844a7a2aba07237b2ae654a39f932f9` | The clean build, ordinary replay, closure audit, external comparison, Nanoda and later full-import checks documented with this draft. |
| M1 | See the separately supplied identity record | Revised presentation, paper-only addition, citation and new review tools. No change to proof or core verification inputs. |

The old manifest of the measured version is included as [measured.sha256](provenance/measured.sha256). Its own digest is `9134fb2410a8f7e896f6a1e2354c42086cd1b2618ba70899cb96d794ca1b326d`. [Continuity](tools/continuity.py) checks this value and the entire current source export. It compares all 1,218 former entries individually. For any selected subset of paths its digest is the SHA-256 of the UTF-8 bytes formed by sorting paths, then writing for each path its lower-case SHA-256, two ASCII spaces, the path and LF. There are no directory entries or self-digests.

| Unchanged scope | Files | SHA-256 of the corresponding list |
|---|---:|---|
| All common files identical as bytes | 1,207 | `5bf6fdbecab7c6fb1b3a488567f6e0134538f308fff62a5c9786c58e630c9b01` |
| All files under `lean/` | 1,100 | `ebc74113e4d5e59e22a4307dc8a6c311a51ab9a3e4f07160e1ceec25460ecbaf` |
| Lean sources under `lean/` including the comparison, tests and audits | 1,080 | `f151165a4fe359629d92d8f6575e330502982d0b0a972625b6f6de76ac3ab609` |
| `lean/`, `python/`, `verify.py` and `paper/five.py` together | 1,157 | `99a54b679a54fae851afe39f1ef61ca427191e676913c0e792bfd1a0efca1272` |
| The earlier TeX sources after undoing the recorded edits | 55 | `f4dab0f730ad01e00bff1539348c48f3df36dcec7da7562808a0f4071dd4cf26` |

The 11 revised files consist of this project's README, notices, four PDFs and five TeX files. [The edit list](provenance/paper-edits.json) lets the checker reconstruct each changed old TeX file and test its digest. Review these edits and the two new TeX inputs. [Author identification](paper/author.tex) affects the layout, links and metadata. [Sections 17–20 of the companion](paper/decoding.tex) add a mathematical argument about the cost of decoding and are outside the earlier proof run. Their source digest is `19eefd6a6ab1d87e05b9afc85264a419b6491339b7bcb09b295de05e87a2e404`. The other twelve additions are citation, provenance, documentation, workflow and review files. A reversible diff identifies changed text. It does not certify that an edit preserves meaning.

### Local measurements, 26 December 2026

The clean run used the measured ZIP on a 24 GiB arm64 host. It had a fresh project directory, external dependency seeds and local sources for the two checkers. It used no GitHub Actions cache. It did **not** test the online retrieval steps. All 38 recorded stages gave their expected results. The driver exited 0. The sample query, the two additional replays and the supplementary dependency audit followed, all with exit 0. One process at a time ran on the same extracted project, with one Lean thread requested. The principal timings are shown below. The first group is a selection of the 38 stages.

| Operation | Exit | Elapsed seconds | What to compare |
|---|---:|---:|---|
| Build | 0 | 2836.11 | 1,074 distinct project modules, 4,867 Lake jobs including dependencies |
| Ordinary leanchecker | 0 | 1618.70 | 1,074 distinct local modules |
| Upstream comparison | 0 | 57.85 | Two targets, 18,841 Lake jobs, 14 equalities and seven controls |
| Fresh.lean | 0 | 115.36 | 8,329 roots, closure of 88,696 declarations, both mutations rejected |
| Export | 0 | 59.28 | 745,425,539 bytes of NDJSON |
| Nanoda | 0 | 63.67 | The matching closure was accepted |
| Nanoda with changed type | 101 | 7.67 | Required rejection of the altered export |
| Nanoda with changed proof | 101 | 7.10 | Required rejection of the altered export |
| `leanchecker -v --fresh Erdos1189` | 0 | 556.050 | Maximum RSS of this process 3,068,821,504 bytes |
| `leanchecker -v --fresh FCBridge` | 0 | 599.287 | Maximum RSS of this process 3,256,762,368 bytes |
| LocalAssumptions1189 | 0 | 40.084 | 17,132 local names, 4,035,690,496 bytes RSS |
| Python graph check | 0 | 3.292 | 85,935 strongly connected components, 165,756,928 bytes RSS |

The sum of the core stage times was 4,884.45 seconds. With the two additional replay times this comes to 6,039.787 seconds. The supplementary audit adds 43.376 seconds, giving 6,083.163 seconds for these recorded stages. This sum excludes preparation between stages, the example, packaging and documentation. No estimate of hosted performance is implied. The maximum in the core's cumulative child RSS field was 5,958,156,288 bytes. It is the high-water mark reported for children under Darwin. The final four rows use separate `wait4` results. None of these measures is the simultaneous peak of all processes. On Linux the corresponding native RSS unit is KiB. When available, cgroup values are additional context for the entire group.

The installed toolchains, dependency trees, the two Lake build directories, working files and evidence of the completed core run totalled 25,887,280 KiB in separate `du -sk` readings, about 24.69 GiB. APFS clones can share physical blocks. The reading omits transient copies of corrupt exports, downloads and unrelated caches. It motivates headroom in the proposed runner checks below.

| Local evidence | SHA-256 |
|---|---|
| Core `verified.json` | `7360c89d892cbbdf51bbd20daad8b270b03d4bd0d035ce9700dce26d8a4f0df3` |
| Core `steps.jsonl` | `dce2d94031b5d0bf64ea80df08ffb0dd4b83ab9c12d344ba090a2c16dc929422` |
| Local proof object inventory | `3738bdb89921cb5812719c002aba07a4e6ce1ad3696975823e0a25742dd8ccfe` |
| Accepted NDJSON export | `38c0cb59dbcb75332e31752d1f702d6fbc7834be3fe96ecc6d8c837897481e4d` |
| Additional checker binary on this machine | `cfde41cb11dde58c84e9c60c551fd104bb2fc1104ad44dca932a923120272a35` |
| Additional replay driver | `df76019c750ead2b410923fa089a9f8de85b5c266481fd04365bb18a7f841fee` |
| Additional `verified-fresh.json` | `ca1e8f6552c17328149116f1abddfeb92207afcaf510bc4b420380a3b48e8f11` |

The supplementary reader produced SHA-256 `a78a5f9fdb0e5373d557c0fdb4f67e1005f3a0fa3788e1ba43388053173d2096` for `assumptions.log` and `9f1ad6992e710e501d4e3f515dfb6577aa0c9f9962382ac361a97836c95f61eb` for `graph.json`. For the two tables compare `61618ccd903711375f43e05c110afe7444a691a69ef0a06daf95561c2686f5ec` (roots) and `6564263779493694e4bf1df5ff187647bc0ad46b9c192fe75bda2cc20a587273` (all local declarations).

These digests identify existing outputs. Timings, paths, binaries and machine-dependent artifacts can differ across reproductions. Check the input hashes, identities, theorem types, names, axioms, controls and diagnostic contents independently. The [example](tools/inspect.lean.txt) returned the minimizing set {2, 3, 4, 5, 10, 12, 15, 20, 30} with charges 89 and 2 at k = 9 and the measured charges 17, 0 and 423285 at k = 5.

The Git audit of M1 is a **separate inputs-only check**. It compares all selected sources to Git objects and binds them to the mathematical inputs of the completed run. The two extra CLI processes used this draft's exact `tools/replay.py` on the measured extraction. The supplementary scripts in this draft also ran on those same objects and records. They are outside the mathematical imports. A second full build of the same proof inputs was deliberately avoided. The complete Git-to-report recipe and hosted workflow are provided for a new independent reproduction. No execution of the entire new wrapper in full mode is inferred from these local checks.

### PDF generation

The four reviewed PDFs have 132, 17, 10 and 20 pages respectively. The new argument occupies the last four pages of the fourth PDF. Build in a separate plain copy so that the original input manifest remains usable. The recorded build used Tectonic 0.17.0, a populated TeX cache and the following options. Prepare an external output directory with a fresh name.

```sh
set -eu
dest="$(mktemp -d)"
export SOURCE_DATE_EPOCH=1798286400
for doc in 1189 rate filters meter
do
  tectonic --untrusted -C --keep-logs -k -o "$dest" "paper/$doc.tex"
done
```

The option `-C` restricts resource lookup to cached resources. Fonts, TeX bundles and engine versions can affect output bytes. Compare pagination, theorem labels, bookmarks and links before using page references with a different build. The checked PDF hashes refer to the distributed files.

## 6. Proposed manual workflow

[lean.yml](.github/workflows/lean.yml) is a local proposal. No hosted run is claimed. It has only a manual `workflow_dispatch` trigger. There is no push, scheduled or pull-request trigger. For a future authorized run, GitHub requires the workflow to be available on the default branch. The selected ref must resolve to the requested commit and supply the very workflow being run. Use the independent values as `target_commit`, `target_tree` and `manifest_sha256`. The workflow compares the SHA of the event, the SHA of the workflow, the selected commit, the checked-out tree and the manifest. A mismatch fails the job.

The actions for checkout and artifact upload are pinned to full revisions. The job requests read access to repository contents and does not persist checkout credentials. It neither restores nor saves an Actions build cache. Before building it checks the absence of the two `.lake` directories. The driver additionally uses an isolated Git export, empty per-run Lake and Mathlib cache locations, disables Lake artifact-cache reuse and requires the two official Mathlib cache steps. This allows upstream library objects. It still requires a separate `Built` entry for every project module. It checks all four object files of the two external targets, including the split parts of the upstream 1189 module. Those four digests are recorded before the additional CLI runs. The proof modules in this version use one main object each and no split parts.

The job is serial, with a 350-minute timeout. A memory or disk failure is an incomplete run. The job checks for a GitHub-hosted Linux x64 machine with at least 40 GiB free before installation and at least 14 GiB usable RAM, considering a visible cgroup limit. Choose an adequately provisioned machine, preferably with 32 GiB of RAM and ample disk for both toolchains. The standard profile requests Ubuntu 24.04. A standard runner may fail the disk preflight. The [standard hosted hardware table](https://docs.github.com/en/actions/reference/runners/github-hosted-runners) lists 14 GB of disk on the usual Linux x64 profile. The large profile requires the repository owner to configure `ERDOS_1189_HOSTED_X64` with the label of a **GitHub-hosted** Linux x64 runner of sufficient capacity. Check the [hosted job limits](https://docs.github.com/en/actions/reference/limits) before any future run. No arbitrary machine label is accepted from a dispatcher.

The job creates a run-specific artifact containing the runner context and the report directory. Its requested retention is 90 days subject to the hosting policy. Access depends on repository and platform permissions. A future public reviewer should retain the raw job log, including checkout, cache and toolchain steps, alongside the artifact. Verify the SHA values, absence of cache restoration, initial directories, effective dependencies, each build and replay, and the final status. A green step list alone is insufficient. Neither a public artifact nor permanent archival is implied by local preparation.

## 7. Review models and credits

The approach was informed by the reviews of [saez4s](https://erdosproblemaday.com/submission/saez4s) and [dxqnfr](https://erdosproblemaday.com/submission/dxqnfr), the author's [#1176 tree](https://github.com/jrusakie/erdos-1176/tree/495651ea9b38b0b8c4b0800fd67cf4cb9d093890), its [verification record](https://github.com/jrusakie/erdos-1176/blob/495651ea9b38b0b8c4b0800fd67cf4cb9d093890/REPRODUCIBILITY.md), its [workflow](https://github.com/jrusakie/erdos-1176/blob/495651ea9b38b0b8c4b0800fd67cf4cb9d093890/.github/workflows/lean.yml) and the [identification on the earlier PDF](https://raw.githubusercontent.com/jrusakie/erdos-1176/b2f0c45ffa9ea683544ee1d1499414377af904cd/1176.pdf). The mathematics, source inventories, executable tests and second checker are specific to #1189. See [NOTICES](NOTICES.md) for prior contributions, licenses and the roles of the author and Codex agents. No endorsement or priority is inferred.
