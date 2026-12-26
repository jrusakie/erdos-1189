import Erdos1189.OrbitRed
namespace Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}

/-! Missing the origin is a product over available labels. -/

theorem factored (d : u.Nodup) (f : ℕ → ℕ → ℂ) :
    ∑ e ∈ opts digit u, ∏ i ∈ u.toFinset, f i (e i) =
    ∏ i ∈ u.toFinset, ∑ t ∈ range i, f i t := by
  induction u with
  | nil => simp [opts]
  | cons i u ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp d
    have m : i ∉ u.toFinset := by simpa using p
    rw [opts,sum_image (join_inj q p _),List.toFinset_cons,prod_insert m,← ih q,
      sum_product,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro e t
    rw [prod_insert m,joined (off ((opts_iff q).mp t).1 p)]
    refine congrArg (_ * ·) (prod_congr rfl ?_)
    intro j b
    rw [joined_off (show i ≠ j from fun y => m (y ▸ b))]

def seed : Device := mono 1 fun i a =>
  (if a.2 = 0 then 1 else 0) - (a.1 : ℚ) / i

def success (S : Mask) (a : ℕ → ℕ) := ∃ i ∈ S, i ∣ a i

theorem component (η : IsPrimitiveRoot ξ (period u.toFinset)) (v : legal u)
    (m : i ∈ u.toFinset) (S : Mask) (a : ℕ → ℕ) :
    ∑ t ∈ range i, ((if t = 0 then 1 else 0) - (bits S i : ℂ) / i) *
      (base u.toFinset ξ i ^ a i)^t = flag (¬(i ∈ S ∧ i ∣ a i)) := by
  have g : 0 < i := size v (List.mem_toFinset.mp m)
  have f : (i : ℂ) ≠ 0 := by exact_mod_cast g.ne'
  simp only [sub_mul,sum_sub_distrib,←mul_sum,character_sum (primitive η v m),
    ite_mul,one_mul,zero_mul,sum_ite_eq',mem_range,g,ite_true,pow_zero]
  by_cases b : i ∈ S <;> by_cases q : i ∣ a i <;>
    simp [bits,b,q,flag,f]

theorem seed_value (η : IsPrimitiveRoot ξ (period u.toFinset)) (d : u.Nodup) (v : legal u)
    (s : S ⊆ u.toFinset) (a : ℕ → ℕ) :
    view u ξ seed S a = flag (¬success S a) := by
  let f (i t : ℕ) := ((if t = 0 then 1 else 0) - (bits S i : ℂ) / i) *
    (base u.toFinset ξ i ^ a i)^t
  have y : view u ξ seed S a = ∑ e ∈ opts digit u, ∏ i ∈ u.toFinset, f i (e i) := by
    simp only [view,value,seed,mono_score d,one_mul,Indicator.letter,Rat.cast_prod,
      Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,
      amp,←prod_mul_distrib,f]
    apply sum_congr rfl
    intro e _
    apply prod_congr rfl
    intro i _
    by_cases q : e i = 0 <;> simp [q]
  rw [y,factored d]
  refine Eq.trans (prod_congr rfl fun i m => component η v m S a) ?_
  by_cases h : success S a
  · rw [show flag (¬success S a) = 0 by simp [flag,h]]
    obtain ⟨i,m,e⟩ := h
    exact prod_eq_zero (s m) (by simp [flag,m,e])
  have t (i : ℕ) (_ : i ∈ u.toFinset) : flag (¬(i ∈ S ∧ i ∣ a i)) = 1 :=
    ite_eq_left (fun g => h ⟨i,g⟩)
  rw [prod_eq_one t]
  simp [flag,h]

end
end Erdos1189.Orbit
