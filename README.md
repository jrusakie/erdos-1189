# Erdős #1189 · The least maximum of an irreducible covering set

**Revision 2 for review** · Juan Rusakiewicz Serna (@jrusakie)

[Paper](1189-ampliado/paper/1189.pdf) · [Supplement](1189-ampliado/paper/rate.pdf) · [Complete archive](1189-ampliado.zip) · [Reproduction guide](1189-ampliado/README.md) · [Credits and AI disclosure](1189-ampliado/NOTICES.md)

This snapshot addresses the [review of 92mdeh](https://erdosproblemaday.com/submission/92mdeh). The [earlier version](https://github.com/jrusakie/erdos-1189/tree/1d0634f03ba9b595323786302f77a6add4ec4b3b) remains available. The archive here preserves the exact files used for local verification.

## Where to start

Each modulus gets one residue. After any deletion, all remaining residues may be chosen afresh. For every integer $k\ge 5$, we seek the least possible largest modulus $m(k)$ of an irreducible covering set of size $k$.

1. **Pointwise minimum.** Sections 1–3 give the entry threshold for each modulus and a terminating recursion that returns an optimum and excludes every lower height. See the [algorithm](1189-ampliado/lean/Erdos1189/JeRun.lean) and [correctness and agreement with the formal answer](1189-ampliado/lean/Erdos1189/JeAnswer.lean#L15-L32). Theorem 15.3 gives a second characterization using divisor matchings.
2. **Growth.** Sections 8–11 prove $m(k)\sim k/(1-\log 2)$. See the [limit in Lean](1189-ampliado/lean/Erdos1189/DaAnswer.lean#L15) and the [supplementary estimates](1189-ampliado/lean/Erdos1189/KzAnswer.lean).
3. **Cost.** Sections 21–26 and the supplement distinguish the number of scans, the work of producing the lists and the cost of testing residue assignments. A large scan can still be expensive. The bit bounds and the explicit exponent 1/20000 are paper arguments.
4. **Scope.** The [original statement](1189-ampliado/lean/spec/1189.lean.txt) and [comparison declarations](1189-ampliado/lean/FCBridge.lean) cover all four questions. Section 29 and the notices describe prior work, including the adaptation of [R. M. Wijaya's counting proof](https://doi.org/10.5281/zenodo.25438616), and the assistance of OpenAI Codex and its subagents.

## Reproduce the checks

Download [1189-ampliado.zip](1189-ampliado.zip) and its [SHA-256 file](1189-ampliado.zip.sha256). In a fresh directory, with the [prerequisites](1189-ampliado/README.md) installed, run the following commands.

```sh
shasum -a 256 -c 1189-ampliado.zip.sha256
unzip 1189-ampliado.zip
cd 1189-ampliado
python3 -I -B verify.py --inputs
python3 -B python/sieved.py 9 --pruned
python3 -I -B verify.py ../evidence-1189 ../scratch-1189
```

The example gives height 30, charge 89 and two failed large scans. The last command runs the full verifier. Use fresh output paths. The [detailed instructions](1189-ampliado/README.md) also describe an offline run.

[Local run log](verifier/control.log) · [Machine-readable results](verifier/verified.json) · [Archive and paper digests](verifier/lectura.json)

The local checks covered 8,101 roots and 88,281 reachable declarations. They used Lean 4.34.1 for the proofs, Lean 4.36.0 for the upstream comparison and Nanoda for a separate kernel check. The records describe this archive only. They are local verification evidence, independent of any editorial verdict.
