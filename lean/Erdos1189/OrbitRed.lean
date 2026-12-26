import Erdos1189.OrbitClosed
namespace Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}

/-! Each tested modulus contributes a subgroup. The composite is
supported on total frequency zero, hence invariant under translation. -/

def spread (L : ℕ) (X : Device) : List ℕ → Device
  | [] => X
  | i::w => anyOf i (congruent L i) (spread L X w)

theorem inherited (d : u.Nodup) (p : 0 < j) (X : Device)
    (q : i = j ∨ confined u i X) :
    confined u i (collect j (congruent (period u.toFinset) j) X) := by
  intro S e t h
  rw [collect_at d,congruent_at d ((opts_iff d).mp t).1 p] at h
  have n := right_ne_zero_of_mul h
  rcases q with rfl|b
  · by_contra f
    simp [f] at n
  exact b _ _ t (right_ne_zero_of_mul n)

theorem confined_all (η : IsPrimitiveRoot ξ (period u.toFinset)) (d : u.Nodup)
    (v : legal u) (X : Device) (s : w.toFinset ⊆ u.toFinset) (m : i ∈ w) :
    confined u i (spread (period u.toFinset) X w) := by
  induction w with
  | nil => exact (List.not_mem_nil m).elim
  | cons j w ih =>
    have h := s (List.mem_toFinset.mpr m)
    have t : j ∈ u := List.mem_toFinset.mp (s (List.mem_toFinset.mpr List.mem_cons_self))
    rw [spread,anyOf]
    apply in_neg d (in_exclude η d v h (inherited d (size v t) _ _) _)
    exact (List.mem_cons.mp m).imp_right (ih (fun _ b => s (List.mem_toFinset.mpr
      (List.mem_cons_of_mem j (List.mem_toFinset.mp b)))))

theorem invariant (η : IsPrimitiveRoot ξ (period u.toFinset)) (d : u.Nodup) (v : legal u)
    (X : Device) (S : Mask) (a : ℕ → ℕ) (n : ℕ) :
    view u ξ (spread (period u.toFinset) X u) S (move a n) =
    view u ξ (spread (period u.toFinset) X u) S a := by
  rw [view,view]
  apply sum_congr rfl
  intro e t
  rw [amp_move ((opts_iff d).mp t).1]
  by_cases z : value (spread (period u.toFinset) X u) u S e = 0
  · simp [z]
  have h : period u.toFinset ∣ load (period u.toFinset) e :=
    Finset.lcm_dvd fun _ m => confined_all η d v X Subset.rfl (List.mem_toFinset.mp m) S e t z
  rw [(η.pow_eq_one_iff_dvd _).mpr h,one_pow,mul_one]

end
end Erdos1189.Orbit
