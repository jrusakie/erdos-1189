/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

-- External comparison only. The files with the proofs do not import this module.
import FormalConjectures.ErdosProblems.«1189»
open Lean Meta Elab Term

-- Read only the original type, abstracting the open answer slot.
elab "abstractAns% " t:ident " by " a:ident : term => do
  let c ← getConstInfo (← resolveGlobalConstNoOverload t)
  let d ← getConstInfo (← resolveGlobalConstNoOverload a)
  unless c.type.containsConst (· == d.name) do throwError "absent answer slot"
  withLocalDeclD (Name.mkSimple "f") d.type fun f => do
    let body := c.type.replace fun e =>
      if e.isConstOf d.name then some f else none
    mkLambdaFVars #[f] body

namespace UpstreamCheck
open Filter Asymptotics
noncomputable def IsCoveringSet (M : Finset ℕ) : Prop :=
  (∀ m ∈ M, 1 < m) ∧ ∃ a : ℕ → ℤ, ∀ z : ℤ, ∃ m ∈ M, z ≡ a m [ZMOD m]

theorem eq_IsCoveringSet : IsCoveringSet = Erdos1189.IsCoveringSet := rfl

noncomputable def IsIrreducibleCoveringSet (M : Finset ℕ) : Prop :=
  IsCoveringSet M ∧ ∀ N : Finset ℕ, N ⊂ M → ¬ IsCoveringSet N

theorem eq_IsIrreducibleCoveringSet : IsIrreducibleCoveringSet = Erdos1189.IsIrreducibleCoveringSet := rfl

noncomputable def irreducibleCount (k : ℕ) : ℕ :=
  {M : Finset ℕ | IsIrreducibleCoveringSet M ∧ M.card = k}.ncard

theorem eq_irreducibleCount : irreducibleCount = Erdos1189.irreducibleCount := rfl

noncomputable def largestModulus (k : ℕ) : Set ℕ :=
  {n | ∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card = k ∧ IsGreatest (M : Set ℕ) n}

theorem eq_largestModulus : largestModulus = Erdos1189.largestModulus := rfl

noncomputable def maxReciprocalSum (k : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card = k ∧
    s = ∑ m ∈ M, (m : ℝ)⁻¹}

theorem eq_maxReciprocalSum : maxReciprocalSum = Erdos1189.maxReciprocalSum := rfl

noncomputable def bbmstTau : ℝ :=
  ∑' t : ℕ, Real.log (((t : ℝ) + 2) / ((t : ℝ) + 1)) ^ 2

theorem eq_bbmstTau : bbmstTau = Erdos1189.bbmstTau := rfl

noncomputable def erdos_1189.parts.iii.answer : ℕ → ℝ := fun k ↦ Real.log (k : ℝ)

theorem eq_erdos_1189_parts_iii_answer : erdos_1189.parts.iii.answer = Erdos1189.erdos_1189.parts.iii.answer := rfl

def spec_parts_i (f : ℕ → ℝ) : Prop :=
      (fun k : ℕ ↦ Real.log (irreducibleCount k : ℝ)) ~[atTop] f
theorem eq_parts_i : spec_parts_i = abstractAns% Erdos1189.erdos_1189.parts.i by Erdos1189.erdos_1189.parts.i.answer := rfl

def spec_parts_ii (f : ℕ → ℕ × ℕ) : Prop :=
  ∀ (k : ℕ)
    (hk : ∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card = k),
    IsLeast (largestModulus k) (f k).1 ∧
      IsGreatest (largestModulus k) (f k).2
theorem eq_parts_ii : spec_parts_ii = abstractAns% Erdos1189.erdos_1189.parts.ii by Erdos1189.erdos_1189.parts.ii.answer := rfl

def spec_parts_iii : Prop :=
      maxReciprocalSum =Θ[atTop] erdos_1189.parts.iii.answer
theorem eq_parts_iii : spec_parts_iii = type_of% @Erdos1189.erdos_1189.parts.iii := rfl

def spec_parts_iv : Prop :=
      {n : ℕ | IsIrreducibleCoveringSet (n.divisors.filter (1 < ·))}.Infinite
theorem eq_parts_iv : spec_parts_iv = type_of% @Erdos1189.erdos_1189.parts.iv := rfl

def spec_variants_sun : Prop :=
  ∀ (p : ℕ) (hp : p.Prime) (hodd : Odd p),
    IsIrreducibleCoveringSet ((2 ^ (p - 1) * p).divisors.filter (1 < ·))
theorem eq_variants_sun : spec_variants_sun = type_of% @Erdos1189.erdos_1189.variants.sun := rfl

def spec_variants_simpson : Prop :=
  ∀ (M : Finset ℕ) (hM : IsIrreducibleCoveringSet M),
    ∀ n ∈ M, n ≤ 2 ^ (M.card - 1)
theorem eq_variants_simpson : spec_variants_simpson = type_of% @Erdos1189.erdos_1189.variants.simpson := rfl

def spec_variants_bbmst : Prop :=
  ∀ (ε : ℝ) (hε : 0 < ε),
    ∀ᶠ k : ℕ in atTop, (irreducibleCount k : ℝ) ≤
      Real.exp ((4 * Real.sqrt bbmstTau / 3 + ε) *
        ((k : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log k)))
theorem eq_variants_bbmst : spec_variants_bbmst = type_of% @Erdos1189.erdos_1189.variants.bbmst := rfl

end UpstreamCheck

#print axioms UpstreamCheck.eq_IsCoveringSet
#print axioms UpstreamCheck.eq_IsIrreducibleCoveringSet
#print axioms UpstreamCheck.eq_irreducibleCount
#print axioms UpstreamCheck.eq_largestModulus
#print axioms UpstreamCheck.eq_maxReciprocalSum
#print axioms UpstreamCheck.eq_bbmstTau
#print axioms UpstreamCheck.eq_erdos_1189_parts_iii_answer
#print axioms UpstreamCheck.eq_parts_i
#print axioms UpstreamCheck.eq_parts_ii
#print axioms UpstreamCheck.eq_parts_iii
#print axioms UpstreamCheck.eq_parts_iv
#print axioms UpstreamCheck.eq_variants_sun
#print axioms UpstreamCheck.eq_variants_simpson
#print axioms UpstreamCheck.eq_variants_bbmst
#print axioms Erdos1189.erdos_1189.parts.i
#print axioms Erdos1189.erdos_1189.parts.ii
#print axioms Erdos1189.erdos_1189.parts.iii
#print axioms Erdos1189.erdos_1189.parts.iv
#print axioms Erdos1189.erdos_1189.variants.sun
#print axioms Erdos1189.erdos_1189.variants.simpson
#print axioms Erdos1189.erdos_1189.variants.bbmst
