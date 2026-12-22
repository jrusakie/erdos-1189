# Reproducing the numerical results

The mathematical proofs and the general Lean theorems do not depend on these runs. Use Python 3.11 or later, a C++17 compiler (Clang or GCC), and a POSIX shell. No external Python packages or SAT libraries are needed. Run in this directory.

~~~bash
mkdir -p build
c++ -O3 -std=c++17 independent.cpp -o build/independent
c++ -O3 -std=c++17 critical.cpp -o build/critical
python3 -m unittest -v
~~~

## All families through size 13

~~~bash
set -euo pipefail
export LC_ALL=C
python3 enumerate_sets.py --list {1..13} | sort > build/python.sorted
./build/independent 13 | sort > build/cpp.sorted
cmp build/python.sorted build/cpp.sorted
wc -l build/python.sorted
uniq -d build/python.sorted > build/repeats.txt
test ! -s build/repeats.txt
python3 -c 'from hashlib import sha256; from pathlib import Path; print(sha256(Path("build/python.sorted").read_bytes()).hexdigest())'
~~~

The two files have **2,474,595** rows each. Each row lists one set in strictly increasing order, with spaces and one LF. Sorting is bytewise. Both SHA-256 digests in the reference run were

~~~text
30b1bda07741a1ab932c5954b3a461e77f26929729438b3a75176122fafddaa1
~~~

For a short run use 11 instead of 13 in both commands, giving 19,545 rows. The C++ program accepts maximum size 1 through 13. Both programs write diagnostics to standard error. The Python summary gives size, count, a set attaining the minimum, one attaining the maximum, maximum reciprocal sum, a maximizing set, and counts by deficiency.

| Size | Families | Minimum | Maximum | Maximum sum |
| ---: | ---: | ---: | ---: | ---: |
| 1–4 | 0 | — | — | — |
| 5 | 1 | 12 | 12 | 4/3 |
| 6 | 4 | 24 | 24 | 17/12 |
| 7 | 15 | 36 | 48 | 35/24 |
| 8 | 65 | 36 | 96 | 14/9 |
| 9 | 318 | 30 | 192 | 17/10 |
| 10 | 2102 | 30 | 384 | 109/60 |
| 11 | 17040 | 36 | 768 | 28/15 |
| 12 | 186568 | 36 | 1536 | 353/180 |
| 13 | 2268482 | 36 | 3072 | 91/45 |

The Python enumeration uses contraction and translation symmetry. The independent C++ enumeration uses a subset transform to exclude smaller covering families, then assigns digits modulo independent prefix permutations. Section 11 of the paper gives the validity arguments.

## Additional minima

~~~bash
python3 minima.py build/critical
~~~

The size-26 and size-27 checks are the longest. For a shorter test, append `--through 23`. The files [upper.txt](upper.txt) and [blockers.txt](blockers.txt) contain positive covering assignments in `modulus:residue` format. Each is verified on a whole period. The witnesses were found with help from CaDiCaL 3.1.1. They are data, and can be verified without the solver.

The lower-bound test removes unavailable prime powers and rules out candidates containing a smaller certified cover. Four lower-bound candidates survive the filters and must be checked directly, three at size 17 and one at size 24. The 14 upper witnesses require a further 287 negative queries, one per deletion. Every query searches again over all residues.

| Size | 14 | 15 | 16 | 17–23 | 24–25 | 26 | 27 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Minimum | 36 | 45 | 48 | 56 | 60 | 70 | 72 |

## Fractional envelope

~~~bash
python3 fractional.py 10 100 1000 10000
~~~

This computes the greedy order in Theorem 2 by exact integer comparisons and prints floating-point illustrations of the area and correction. The last column estimates a logarithm. The exact counts are in the first table.
