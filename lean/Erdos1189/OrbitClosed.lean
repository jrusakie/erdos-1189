import Erdos1189.OrbitAny
namespace Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}

/-! Each divisibility condition, once imposed, survives every later
cyclic product. This includes the singular frequency at zero. -/

def confined (u : List ℕ) (i : ℕ) (X : Device) :=
  ∀ S, ∀ e ∈ opts digit u, value X u S e ≠ 0 → i ∣ load (period u.toFinset) e

theorem single (ξ : ℂ) (i : ℕ) (t : e.support ⊆ U) :
    base U ξ i ^ load (period U) e = amp U ξ (fun _ => 1) e ^ (period U / i) := by
  rw [load_amp t,base,←pow_mul,←pow_mul,mul_comm]

theorem closed (η : IsPrimitiveRoot ξ (period u.toFinset)) (d : u.Nodup) (v : legal u)
    (m : i ∈ u.toFinset) (f : e ∈ opts digit u) (g : b ∈ opts digit u)
    (y : i ∣ load (period u.toFinset) (sub u e b)) (z : i ∣ load (period u.toFinset) b) :
    i ∣ load (period u.toFinset) e := by
  have t := primitive η v m
  rw [←t.pow_eq_one_iff_dvd,single ξ i ((opts_iff d).mp (sub_mem d v e b)).1] at y
  rw [←t.pow_eq_one_iff_dvd,single ξ i ((opts_iff d).mp g).1] at z
  rw [←t.pow_eq_one_iff_dvd,single ξ i ((opts_iff d).mp f).1]
  have h := amp_add η v (fun _ => 1) (sub u e b) b
  rw [minus_plus d v g f] at h
  rw [h,mul_pow,y,z,one_mul]

theorem in_unit (d : u.Nodup) (i : ℕ) : confined u i pin := by
  intro S e t q
  rw [pin_score ((opts_iff d).mp t).1] at q
  by_cases a : e = 0
  · rw [a,load_zero]; exact dvd_zero _
  exact (q (ite_eq_right a)).elim

theorem in_neg (d : u.Nodup) (x : confined u i X) : confined u i (complement X) := by
  intro S e t q
  rw [value,complement,plus_score,minus_score] at q
  by_contra b
  exact q (by rw [show score pin u (Indicator.letter S e) = 0 from
    Classical.byContradiction fun a => b (in_unit d i S e t a),show score X u (Indicator.letter S e) = 0 from
    Classical.byContradiction fun a => b (x S e t a),neg_zero,add_zero])

theorem in_mult (d : u.Nodup) (x : confined u i X) (r : ℚ) : confined u i (mult r X) := by
  intro S e t q
  rw [mult_at d] at q
  exact x _ _ t (right_ne_zero_of_mul q)

theorem in_product (η : IsPrimitiveRoot ξ (period u.toFinset)) (d : u.Nodup) (v : legal u)
    (m : i ∈ u.toFinset) (x : confined u i X) (y : confined u i Y) :
    confined u i (star X Y) := by
  intro S e f h
  rw [convolution d] at h
  obtain ⟨b,t,q⟩ := exists_ne_zero_of_sum_ne_zero h
  exact closed η d v m f t (y _ _ (sub_mem d v _ _) (right_ne_zero_of_mul q))
    (x _ _ t (left_ne_zero_of_mul q))

theorem in_exclude (η : IsPrimitiveRoot ξ (period u.toFinset)) (d : u.Nodup) (v : legal u)
    (m : i ∈ u.toFinset) (x : confined u i X) (n : ℕ) : confined u i (exclude X n) := by
  induction n with
  | zero => exact in_unit d _
  | succ n ih => exact in_product η d v m ih (in_neg d (in_mult d x _))

end
end Erdos1189.Orbit
