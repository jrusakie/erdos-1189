import Erdos1189.WLower

/-! Specialization of the bound of Balister et al. and the proof deposited by
R. M. Wijaya to the locally defined set count. Types adapted from Google
DeepMind Formal Conjectures, Apache 2.0, copyright 2026 The Formal
Conjectures Authors. See the accompanying notices. -/
namespace Erdos1189
open Filter Asymptotics

noncomputable def erdos_1189.parts.i.answer : ℕ → ℝ := fun k =>
  (4 * Real.sqrt bbmstTau / 3) * ((k : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log k))

theorem erdos_1189.parts.i :
    (fun k : ℕ ↦ Real.log (irreducibleCount k : ℝ)) ~[atTop] erdos_1189.parts.i.answer :=
  Count1189.asymptotic Count1189.finiteCounts Count1189.primeLimit Erdos1189BBMST.bbmst_main

theorem erdos_1189.variants.bbmst (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (irreducibleCount k : ℝ) ≤
      Real.exp ((4 * Real.sqrt bbmstTau / 3 + ε) *
        ((k : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log k))) :=
  Erdos1189BBMST.bbmst_main ε hε

theorem erdos_1189.variants.simpson (M : Finset ℕ) (hM : IsIrreducibleCoveringSet M) :
    ∀ n ∈ M, n ≤ 2 ^ (M.card - 1) := modulus_bound hM

theorem not_isCoveringSet_empty : ¬ IsCoveringSet ∅ := by
  rintro ⟨_, a, ha⟩
  obtain ⟨m, hm, _⟩ := ha 0
  exact Finset.notMem_empty _ hm

end Erdos1189
