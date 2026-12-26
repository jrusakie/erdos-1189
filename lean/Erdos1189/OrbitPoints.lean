import Erdos1189.OrbitHoles
namespace Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}

/-! Relate the natural shift variable to both signs of the original
integer quantified by Formal Conjectures. -/

theorem divisible (i n r : ℕ) :
    i ∣ r+n ↔ -(n : ℤ) ≡ (r : ℤ) [ZMOD i] := by
  rw [Int.modEq_iff_dvd,sub_neg_eq_add]
  exact_mod_cast Iff.rfl

theorem to_integers (v : legal u) (s : S ⊆ u.toFinset) (f : covers S a) :
    IsCoveringSet S := by
  refine ⟨fun i m => v i (s m),fun i => (a i : ℤ),fun z => ?_⟩
  have t := Nat.pos_of_ne_zero (period_ne v)
  obtain ⟨i,m,e⟩ := f (rep (-z) t).val
  have y : (i : ℤ) ∣ period u.toFinset := by exact_mod_cast divides_period (s m)
  have g := ((rep_modEq (-z) t).symm.of_dvd y).neg
  rw [neg_neg] at g
  exact ⟨i,m,g.trans ((divisible _ _ _).mp e)⟩

theorem from_integers (v : legal u) (s : S ⊆ u.toFinset) (h : IsCoveringSet S) :
    ∃ a : ℕ → ℕ, (∀ i ∈ u.toFinset, a i < i) ∧ covers S a := by
  obtain ⟨_,b,t⟩ := h
  let a := fun i : ℕ => (b i % (i : ℤ)).toNat
  refine ⟨a,fun i m => (rep (b i) (Nat.zero_lt_one.trans (v i m))).isLt,fun n => ?_⟩
  obtain ⟨i,m,e⟩ := t (-(n : ℤ))
  exact ⟨i,m,(divisible _ _ _).mpr
    (e.trans (rep_modEq (b i) (Nat.zero_lt_one.trans (v i (s m)))).symm)⟩

theorem congruent_marks (s : ∀ i ∈ S, a i = z i) : covers S a ↔ covers S z := by
  unfold covers success
  refine forall_congr' fun n => exists_congr fun i => and_congr_right fun t => ?_
  rw [move,move,s i t]

end
end Erdos1189.Orbit
