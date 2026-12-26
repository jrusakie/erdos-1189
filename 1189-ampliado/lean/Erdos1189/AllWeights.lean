import Erdos1189.PatternRule
/-! An exact version with a finite alphabet and one for all positive weights.
The same rational coefficient must be used every time the same weighted
subset occurs. -/
namespace Erdos1189.Pattern
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {u v : List ℕ} {S T U D : Finset ℕ}
    {L k m i j n r d : ℕ} {b c : Index} {a g : ℕ → ℕ} {f p : Index → ℚ}

open Erdos1189.Phase

def Priced (L k : ℕ) (U : Finset ℕ) :=
  ∃ p : Index → ℚ, ∀ a : ℕ → ℕ, (∀ i ∈ U, 0 < a i) → score L k U p a = 1

theorem finite_test (v : ∀ i ∈ U, 1 < i) (t : k ≤ r) :
    (∃ p, identity (period U) k r U p) ↔
      ∃ S ⊆ U, S.card ≤ k ∧ IsCoveringSet S := by
  let L := period U
  have h := simple_rule (L:=L) (k:=k) (r:=r) (sort_nodup U (· ≤ ·))
  rw [sort_toFinset,←Bool.not_eq_true,
    at_least (Nat.pos_of_ne_zero (period_ne v)) (fun _ m => divides_period m) t,not_not] at h
  exact h.symm.trans (exists_congr fun S => and_congr_right fun s =>
    and_congr_right fun _ => Grid.period_iff v s)

def wrap (L n : ℕ) := if n = 0 then 0 else n%L+L

theorem wrap_eq (L n : ℕ) : wrap L n ≡ n [MOD L] := by
  by_cases e : n = 0
  · simp [wrap,e,Nat.ModEq]
  rw [wrap,ite_eq_right e,Nat.ModEq,Nat.add_mod_right,Nat.mod_mod]

theorem same_groups (a : ℕ → ℕ) :
    groups L k U (wrap L ∘ a) = groups L k U a := by
  have w (T : Finset ℕ) :
      ∑ i ∈ T, (wrap L ∘ a) i * (L/i) ≡ ∑ i ∈ T, a i * (L/i) [MOD L] := by
    induction T using Finset.induction_on with
    | empty => exact Nat.ModEq.refl _
    | @insert i T h ih =>
      rw [sum_insert h,sum_insert h]
      exact ((wrap_eq L (a i)).mul_right _).add ih
  ext T
  rw [mem_groups,mem_groups,(w T).dvd_iff (dvd_refl _)]

theorem same_trace (L : ℕ) (a : ℕ → ℕ) (T : Finset ℕ) :
    Finsupp.mapRange (wrap L) (by simp [wrap]) (trace a T) = trace (wrap L ∘ a) T := by
  ext i
  rw [Finsupp.mapRange_apply,weight_at,weight_at]
  by_cases t : i ∈ T <;> simp [t,wrap]

theorem prices (v : ∀ i ∈ U, 1 < i) :
    Priced (period U) k U ↔ ∃ S ⊆ U, S.card ≤ k ∧ IsCoveringSet S := by
  constructor
  · rintro ⟨p,h⟩
    exact (finite_test v le_rfl).mp ⟨p,fun a e => h a (fun i m => (e i m).1)⟩
  · intro h
    let L := period U
    have l : 0 < L := Nat.pos_of_ne_zero (period_ne v)
    obtain ⟨p,t⟩ := (finite_test v (Nat.le_add_right k (2*L))).mpr h
    refine ⟨fun b => p (Finsupp.mapRange (wrap L) (by simp [wrap]) b),fun a e => ?_⟩
    have y : ∀ i ∈ U, 0 < (wrap L ∘ a) i ∧ (wrap L ∘ a) i ≤ k+2*L+1 := by
      intro i m
      have g := Nat.mod_lt (a i) l
      rw [Function.comp_apply,wrap,ite_eq_right (e i m).ne']
      omega
    change score L k U _ _ = 1
    rw [← t (wrap L ∘ a) y,score,score]
    simp only [L,same_groups,same_trace]

theorem integer_subtotal (v : ∀ i ∈ U, 1 < i)
    (w : ∃ S ⊆ U, S.card ≤ k ∧ IsCoveringSet S) (y : ∀ i ∈ U, 0 < a i) :
    ∃ T ⊆ U, T.Nonempty ∧ T.card ≤ k ∧ period U ∣ ∑ i ∈ T, a i * (period U/i) := by
  obtain ⟨p,h⟩ := (prices v).mpr w
  have t := h a y
  have e : (groups (period U) k U a).Nonempty := by
    by_contra q
    rw [score,not_nonempty_iff_eq_empty.mp q,sum_empty] at t
    contradiction
  obtain ⟨T,m⟩ := e
  obtain ⟨l,s,r,z⟩ := mem_groups.mp m
  exact ⟨T,s,nonempty_iff_ne_empty.mpr l,r,z⟩

theorem irreducible (v : ∀ i ∈ U, 1 < i) (p : U.Nonempty) :
    IsIrreducibleCoveringSet U ↔
      Priced (period U) U.card U ∧ ¬ Priced (period U) (U.card-1) U := by
  rw [Phase.irreducible v Subset.rfl le_rfl rfl (card_pos.mpr p),
    ←Bool.not_eq_true,blocks v Subset.rfl le_rfl,not_not,
    blocks v Subset.rfl (Nat.sub_le ..),prices v,prices v]
end
end Erdos1189.Pattern
