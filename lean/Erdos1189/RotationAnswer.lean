import Erdos1189.RotationWitness
namespace Erdos1189.Rotation
open Finset Erdos1189.Register Erdos1189.Grid
open Erdos1189.Orbit
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A : Finset ℕ} {a z g : ℕ → ℕ}
    {F : Machine K ℕ → Machine K ℕ} {M N : Machine K ℕ}
open Erdos1189.Transport Erdos1189.Transport.Direct
open Erdos1189.Indicator

/-! No input oracle or coefficient field of characteristic zero is
required for the pointwise minimum. Arithmetic on prices is separate
from the field arithmetic used to propagate Boolean constraints. -/

theorem answer (h : 5 ≤ k) :
    realizes (winner k) (marks k (horizon k) (winner k)) ∧
    (∀ i ∈ winner k, marks k (horizon k) (winner k) i < i) ∧ (winner k).card = k ∧
    (∀ i ∈ winner k, ∀ b : ℕ → ℤ, ∃ z : ℤ, ∀ m ∈ (winner k).erase i,
      ¬ z ≡ b m [ZMOD m]) ∧
    IsLeast (largestModulus k) (Direct.height (winner k)) ∧
    rule k = some (erdos_1189.parts.ii.answer k).1 ∧
    IsGreatest (largestModulus k) (3 * 2^(k-3)) := by
  obtain ⟨i,t,l⟩ := optimal h
  obtain ⟨m,r⟩ := recovered (solved heights (found h)).1
  refine ⟨m,r,t,?_,l,returns h,sharp_maximum k h⟩
  intro j q b
  by_contra! p
  exact (irreducible_iff_deletions.mp i).2 j q ⟨fun _ z => i.1.1 _ (mem_erase.mp z).2,b,p⟩

def payoff (k : ℕ) :=
  match solve Binary k (3 * 2^(k-3)) rich with
  | none => (0 : ℚ)
  | some S => rationalMass S

theorem upper_box (t : IsIrreducibleCoveringSet S) (e : S.card = k) :
    S ∈ RankGap.boxSet k (3 * 2^(k-3)) := by
  have g := Direct.at_height t.1.nonempty
  have q := (sharp_maximum k (by rw [←e]; exact at_least_five t)).2
    (show Direct.height S ∈ largestModulus k from ⟨S,t,e,g⟩)
  exact RankGap.mem_boxSet.mpr ⟨t,e,fun _ m => (g.2 m).trans q⟩

theorem payoff_exact (k : ℕ) : (payoff k : ℝ) = maxReciprocalSum k := by
  change _ = sSup (values k)
  rw [payoff]
  cases e : solve Binary k (3 * 2^(k-3)) rich with
  | none =>
    have l := (negative_iff Binary sums _ _).mp e
    have z : values k = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨A,i,c,_⟩
      exact (l _ ⟨A,i,c,Direct.at_height i.1.nonempty⟩).not_ge
        (Direct.height_le (RankGap.mem_boxSet.mp (upper_box i c)).2.2)
    rw [z,Real.sSup_empty]
    exact Rat.cast_zero
  | some S =>
    obtain ⟨h,t⟩ := richest e
    obtain ⟨i,c,_⟩ := RankGap.mem_boxSet.mp h
    suffices IsGreatest (values k) (rationalMass S : ℝ) from this.csSup_eq.symm
    refine ⟨⟨S,i,c,cast_mass S⟩,?_⟩
    rintro _ ⟨A,j,r,rfl⟩
    rw [←cast_mass]
    exact_mod_cast t A (upper_box j r)

end
end Erdos1189.Rotation
