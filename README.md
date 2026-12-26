# Erdős #1189 · M1 · Local verification evidence

[Source at the exact revision](https://github.com/jrusakie/erdos-1189/tree/4c80f3fd8d0bcce0315f3b36421172d3f3c76e6c) · [Instructions](https://github.com/jrusakie/erdos-1189/blob/4c80f3fd8d0bcce0315f3b36421172d3f3c76e6c/REPRODUCIBILITY.md) · [ZIP of those sources](1189-M1.zip) · [ZIP digest](1189-M1.zip.sha256)

This evidence snapshot accompanies the research draft by Juan Rusakiewicz Serna. It records local runs. Its Git history is independent of the source tree. Use the **source** commit below for any proof rebuild.

| Input | Requested identity |
|---|---|
| Source commit | `4c80f3fd8d0bcce0315f3b36421172d3f3c76e6c` |
| Source tree | `bff19a79150a825b4c0db588fb96d5fb567e538e` |
| SHA-256 of source SHA256SUMS | `2500a2a1acff5eb8b59f3013c5ad40d41950d164a1a8e3f21cb05c4bf49413ce` |
| SHA-256 of source ZIP | `1b1da0cb5cadd1c20be23bac839df15de59248fa5b355abd86958b24fcaf549e` |

## What was checked

- [Clean core build and checker log](core/control.log) and [summary](core/verified.json). The measured source package was rebuilt using pinned external dependencies. It covers 1,074 project modules, 8,329 roots, 88,696 reachable declarations, the Formal Conjectures comparison, the Lean replay and the separate Nanoda check with negative controls.
- [Two full import replays](core/cli/control.log) with `leanchecker --fresh` on Erdos1189 and FCBridge. The [machine-readable record](core/cli/verified-fresh.json) identifies the measured build.
- [M1 source identity](identity/checkout.json) and [continuity](identity/continuity.json). All 1,157 proof, core checker and example inputs match that build. The archive digest in the earlier run identifies the measured archive. M1 adds editorial changes, a mathematical argument on rereading assignments in the paper and verification tooling. The M1 Git check was inputs-only. Its extra paper argument needs mathematical review.
- [Axiom dependency audit](axioms/graph.json), [roots](axioms/roots.tsv) and [discrepancies](axioms/differences.json). A transitive traversal found additional paths to Classical.choice missing from imported per-name summaries. None of the affected roots is an answer theorem. Only propext, Classical.choice and Quot.sound occur.
- [Source notices, credits and AI assistance](https://github.com/jrusakie/erdos-1189/blob/4c80f3fd8d0bcce0315f3b36421172d3f3c76e6c/NOTICES.md).
