import Erdos1189.OrbitMove
namespace Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}

/-! Each projector costs at most one label-sized remainder register. -/

def congruent (L i : ℕ) : Device :=
  if f : 0 < i then
    let _ : NeZero i := ⟨f.ne'⟩
    remainder i (fun j a => ((a.2*(L/j) : ℕ) : ZMod i))
      (fun z => if z = 0 then 1 else 0)
  else Register.zero _ _

def free (i : ℕ) : Device := allOf ℚ (fun j a => j = i → a.2 = 0)

def collect (i : ℕ) (gate X : Device) := mult i (times gate X)

theorem congruent_at (d : u.Nodup) (t : e.support ⊆ u.toFinset)
    (f : 0 < i) (L : ℕ) (S : Mask) :
    value (congruent L i) u S e = if i ∣ load L e then 1 else 0 := by
  have : NeZero i := ⟨f.ne'⟩
  have h : load L e = ∑ j ∈ u.toFinset, e j * (L/j) :=
    Finsupp.sum_of_support_subset e t _ (by simp)
  simp only [value,congruent,dite_eq_left f,remainder_score _ _ _ _ d,Indicator.letter,
    ←Nat.cast_sum,ZMod.natCast_eq_zero_iff,h]

theorem congruent_width (f : 0 < i) (L : ℕ) : width (congruent L i) = i := by
  have : NeZero i := ⟨f.ne'⟩
  rw [congruent,dite_eq_left f]
  exact remainder_width _ _ _

theorem free_at (m : i ∈ u.toFinset) (S : Mask) (e : Index) :
    value (free i) u S e = if e i = 0 then 1 else 0 := by
  have h : (∀ j ∈ u, j = i → e j = 0) ↔ e i = 0 :=
    ⟨fun z => z i (List.mem_toFinset.mp m) rfl,fun z j _ h => by rw [h,z]⟩
  simp only [value,free,all_score,Indicator.letter,h]

theorem collect_at (d : u.Nodup) (i : ℕ) (G X : Device) (S : Mask) (e : Index) :
    value (collect i G X) u S e = i * (value G u S e * value X u S e) := by
  rw [collect,mult_at d,value,times_score,value,value]

theorem gather (d : u.Nodup) (G X : Device) (S : Mask) (a : ℕ → ℕ)
    (f : ℕ → (ℕ → ℕ))
    (h : ∀ e ∈ opts digit u,
      ∑ t ∈ range i, amp u.toFinset ξ (f t) e =
        amp u.toFinset ξ a e * ((i : ℂ) * (value G u S e : ℂ))) :
    view u ξ (collect i G X) S a = ∑ t ∈ range i, view u ξ X S (f t) := by
  simp only [view,collect_at d,Rat.cast_mul,Rat.cast_natCast]
  rw [sum_comm (s:=range i)]
  apply sum_congr rfl
  intro e m
  rw [←mul_sum,h e m]
  ring

theorem gather_move (η : IsPrimitiveRoot ξ (period u.toFinset)) (d : u.Nodup) (v : legal u)
    (m : i ∈ u.toFinset) (X : Device) (S : Mask) (a : ℕ → ℕ) :
    view u ξ (collect i (congruent (period u.toFinset) i) X) S a =
    ∑ t ∈ range i, view u ξ X S (move a ((period u.toFinset/i)*t)) := by
  apply gather d
  intro e h
  have b := ((opts_iff d).mp h).1
  rw [average_move η v m b,congruent_at d b (size v (List.mem_toFinset.mp m))]
  split <;> simp

theorem gather_vary (η : IsPrimitiveRoot ξ (period u.toFinset)) (d : u.Nodup) (v : legal u)
    (m : i ∈ u.toFinset) (X : Device) (S : Mask) (a : ℕ → ℕ) :
    view u ξ (collect i (free i) X) S a =
    ∑ t ∈ range i, view u ξ X S (vary i a t) := by
  apply gather d
  intro e h
  rw [average_site η v d m h,free_at m]
  split <;> simp

end
end Erdos1189.Orbit
