# Irreducible covering sets

**Juan Rusakiewicz Serna** · Research draft · December 2026

[Erdős problem 1189](https://www.erdosproblems.com/1189) · [Paper](1189.pdf) · [TeX source](1189.tex) · [Lean conclusions](lean/Check.lean) · [Reproduction](experiments/README.md)

[![Lean](https://github.com/jrusakie/erdos-1189/actions/workflows/lean.yml/badge.svg)](https://github.com/jrusakie/erdos-1189/actions/workflows/lean.yml)

Choose a finite set of distinct moduli above one. A covering assignment selects one residue at each modulus so that their classes cover every integer. The set is irreducible if a covering assignment exists and every proper subset fails, even after **all remaining residues are reassigned**.

## Results

The paper gives a finite coefficient formula for the number $I(k)$ of irreducible sets of size $k$, both extremes $m(k),M(k)$ of the largest modulus, and the full distribution of reciprocal sums. Two integer zero tests compare the number of covers with the total number after one deletion. Only the surviving sets contribute to a single univariate coefficient. The inputs are given explicitly in terms of the size and cutoff. The expression can be very large.

For the logarithm the paper gives the finer estimate

$$
\log I(k) = J(k) - \frac{k}{2}\log(k\log k) + Ck + o(k).
$$

$J(k)$ is the area under a fractional knapsack curve with one item of cost $p-1$ and value $\log(1+1/e)$ for each prime $p$ and depth $e\ge1$. Section 4 specifies the constant $C$. Theorem 2 gives the stronger finite-sum correction with an explicit order of error. The proof uses a splitting lemma and a prefix inequality for restricted covers. The exact counting formula is separate from this estimate. A relative asymptotic for $I(k)$ remains open.

The largest possible modulus is $3\cdot2^{k-3}$ for $k\ge5$. One construction at every sufficiently large size attains both of the following bounds, where $R(k)$ is the largest reciprocal sum.

$$
m(k) \le k(\log k+\log\log k-1+o(1)),\qquad
R(k) \ge \tfrac12\log k + (\tfrac12+\gamma)\log\log k-O(1).
$$

The formula for $m(k)$ returns its exact value at each admissible input. Its sharp asymptotic growth remains open.

## What is checked

| Result | Verification |
| --- | --- |
| General digit expansion, prime-power multiplicity and bounds | Lean in [Expansion](lean/Erdos1189/Expansion.lean), [Simpson](lean/Erdos1189/Simpson.lean) and [Top](lean/Erdos1189/Top.lean) |
| Count and both extrema by coefficient extraction | Lean in [Coefficient](lean/Erdos1189/Coefficient.lean) and the [main file](lean/Erdos1189.lean) |
| Reciprocal maximum and weighted identity | Lean in [Weighted](lean/Erdos1189/Weighted.lean) |
| Admissible sizes, sharp maximum and Sun's divisor family | Lean in [Maximum](lean/Erdos1189/Maximum.lean) and [Sun](lean/Erdos1189/Sun.lean) |
| Integer splitting lemma for exact listing | Lean in [Short](lean/Erdos1189/Short.lean) |
| Refined counting estimate, growth bounds and running time | Mathematical proofs in Sections 4–10 of the paper |
| Small values | Independent Python and C++ searches through size 13, with additional minimum checks through size 27 |

The theorem on both extrema uses the existence hypothesis of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/ErdosProblems/1189.lean). The file [Maximum.lean](lean/Erdos1189/Maximum.lean) also proves its equivalence to $k\ge5$.

## Reproduce the formal verification

The project pins Lean and Mathlib v4.34.1. From the repository root with Elan, Python 3 and a C++17 compiler available, run

~~~bash
(cd lean && lake exe cache get)
bash verify.sh
~~~

This builds the library, reports the statements and axiom dependencies, checks the allowlist and replays the project modules with Lean's kernel checker. Use `bash verify.sh --fresh` for the longer replay including imported modules. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. A manually dispatched [GitHub workflow](.github/workflows/lean.yml) adds the Lean Action audit, unit tests, agreement of both enumeration programs through size 11 and a check of the additional minima through size 23. Larger tables can be reproduced locally.

## Context and attribution

Credit for the leading logarithm, the sharp maximum and earlier growth estimates is discussed in the paper. These include work of Balister, Bollobás, Morris, Sahasrabudhe and Tiba, van Doorn, Paratelligent Research Agent and Pickhardt, Snyder, Öztürk and Wijaya. The infinite divisor family is Sun's theorem. For the adapted problem declarations see [NOTICE](lean/NOTICE).

OpenAI Codex (GPT-6) developed the arguments, Lean files, computational checks and text with the author's research goals and problem selection. The draft is submitted for independent review. Please refer to the specific revision when citing a result.
