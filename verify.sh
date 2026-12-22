#!/usr/bin/env bash
# The optional --fresh flag includes the imported Lean and Mathlib modules.
set -euo pipefail
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
cd "$(dirname "$0")"
cd lean
lean --version
lake build Erdos1189
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean -DautoImplicit=false Check.lean | tee "$log"
python3 - "$log" <<'PY'
import re
import sys

with open(sys.argv[1], encoding="utf-8") as source:
    got = re.findall(r"'(.*?)' depends on axioms: \[(.*?)\]", source.read())
expected = {
    "Erdos1189.strict_expansion",
    "Erdos1189.bounded_split",
    "Erdos1189.simpson",
    "Erdos1189.cutoff",
    "Erdos1189.prime_multiplicity",
    "Erdos1189.power_bound",
    "Erdos1189.sharp_cutoff",
    "Erdos1189.extremal_irreducible",
    "Erdos1189.admissible_size",
    "Erdos1189.sharp_maximum",
    "Erdos1189.erdos_1189.variants.sun",
    "Erdos1189.erdos_1189.parts.iv",
    "Erdos1189.sieve_eq",
    "Erdos1189.test_iff",
    "Erdos1189.coefficient_count",
    "Erdos1189.formula_eq",
    "Erdos1189.weighted_eq",
    "Erdos1189.distribution_eq",
    "Erdos1189.erdos_1189_count",
    "Erdos1189.erdos_1189.parts.ii",
    "Erdos1189.erdos_1189_reciprocal",
}
if {name for name, _ in got} != expected:
    raise SystemExit("Missing conclusion in the axiom report")
for name, axioms in got:
    if not set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("Unexpected axioms in " + name)
print("Axiom lists checked.")
PY
lake env leanchecker -v Erdos1189
echo "Replay of all local modules passed."
if [[ "${1:-}" = --fresh ]]; then
  lake env leanchecker --fresh -v Erdos1189
  echo "Transitive replay passed."
fi
