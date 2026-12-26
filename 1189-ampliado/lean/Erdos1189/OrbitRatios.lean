import Erdos1189.OrbitMatching
namespace Erdos1189.Barrier
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K R : Type} [Field K] [Field R] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {P : Collection}

/-! Each orbit of doubling has a point in the upper half. -/
variable [Fact p.Prime]

def dyadic (p : ℕ) (j : ZMod (p-1)) : ZMod p := 2 ^ j.val

theorem two_ne (h : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  have v : (2 : ZMod p).val = 2 := by
    simpa using (ZMod.val_natCast p 2).trans (Nat.mod_eq_of_lt h)
  exact (ZMod.val_ne_zero _).mp (by omega)

theorem dyadic_ne (h : 3 ≤ p) (j : ZMod (p-1)) : dyadic p j ≠ 0 :=
  pow_ne_zero _ (two_ne h)

theorem reduce (h : 3 ≤ p) (n : ℕ) :
    dyadic p (n : ZMod (p-1)) = (2 : ZMod p) ^ n := by
  have t := congrArg (fun m => (2 : ZMod p)^m) (Nat.mod_add_div n (p-1))
  rw [pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one (two_ne h),one_pow,mul_one] at t
  rw [dyadic,ZMod.val_natCast,t]

variable [NeZero (p-1)]

theorem dyadic_action (h : 3 ≤ p) (i j : ZMod (p-1)) :
    dyadic p (i+j) = dyadic p i * dyadic p j := by
  have e := reduce h (i.val+j.val)
  rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,pow_add] at e
  exact e

theorem upper (h : 3 ≤ p) {x : ZMod p} (v : x ≠ 0) :
    ∃ i : ZMod (p-1), (p-1)/2 < (dyadic p i * x).val := by
  obtain ⟨i,_,m⟩ := exists_max_image univ (fun j => (dyadic p j * x).val)
    (univ_nonempty : (univ : Finset (ZMod (p-1))).Nonempty)
  have f := m (((1:ℕ):ZMod (p-1))+i) (mem_univ _)
  rw [dyadic_action h,reduce h,pow_one,mul_assoc,two_mul] at f
  have e := ((ZMod.val_ne_zero _).mpr (mul_ne_zero (dyadic_ne h i) v))
  refine ⟨i,?_⟩
  by_contra! a
  rw [ZMod.val_add,Nat.mod_eq_of_lt (by omega)] at f
  omega

theorem assignment (h : 3 ≤ p) :
    ∃ f : ZMod (p-1) → ZMod p, Function.Injective f ∧ (∀ i, f i ≠ 0) ∧
      (∀ x ≠ 0, ∃ i, f i = x) ∧
      ∀ i (n : ℕ), n ≤ (p-1)/2 → f i ≠ n * dyadic p i := by
  let F : Finset (ZMod p) := univ.erase 0
  have y (x : ZMod p) : x ∈ F ↔ x ≠ 0 := by simp [F]
  have z : F.card = Fintype.card (ZMod (p-1)) := by
    unfold F
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card,ZMod.card]
  obtain ⟨f,d,t,u,c⟩ := rotate_matching (dyadic p) (dyadic_ne h) (dyadic_action h) z
    (fun i x j => (y _).mpr (mul_ne_zero (dyadic_ne h i) ((y _).mp j)))
    (fun x => (p-1)/2 < x.val) (fun x j => upper h ((y _).mp j))
  refine ⟨f,d,fun i => (y _).mp (t i),fun x s => u x ((y x).mpr s),?_⟩
  intro i n l b
  obtain ⟨a,r,e⟩ := c i
  rw [e,mul_comm (n : ZMod p)] at b
  have g := mul_left_cancel₀ (dyadic_ne h i) b
  rw [g,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)] at r
  omega

end
end Erdos1189.Barrier
