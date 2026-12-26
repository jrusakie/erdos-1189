import Erdos1189.OrbitPhase
namespace Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}

/-! One local sum per letter implements a full cyclic convolution. -/

def star (X Y : Device) : Device :=
  Register.fold
    (times (reletter X (fun _ (a : ℕ × ℕ × ℕ) => (a.1,a.2.2)))
      (reletter Y (fun i a => (a.1,minusAt i a.2.1 a.2.2))))
    (fun i _ => digit i) (fun _ a e => (a.1,a.2,e))

theorem convolution (d : u.Nodup) (X Y : Device) (S : Mask) (e : Index) :
    value (star X Y) u S e =
    ∑ b ∈ opts digit u, value X u S b * value Y u S (sub u e b) := by
  rw [value,star,fold_score _ _ _ _ d]
  apply sum_congr rfl
  intro b _
  rw [times_score,reletter_score,reletter_score]
  refine congrArg (value X u S b * ·) ?_
  apply score_ext
  exact fun i h => Prod.ext rfl (sub_at h e b).symm

theorem swap (η : IsPrimitiveRoot ξ (period u.toFinset)) (d : u.Nodup) (v : legal u)
    (X Y : Device) (S : Mask) (a : ℕ → ℕ) (m : b ∈ opts digit u) :
    ∑ e ∈ opts digit u, ((value X u S b : ℂ) * (value Y u S (sub u e b) : ℂ)) *
      amp u.toFinset ξ a e =
    (value X u S b : ℂ) * amp u.toFinset ξ a b * view u ξ Y S a := by
  rw [←turn_sum d v m,view,mul_sum]
  apply sum_congr rfl
  intro e t
  rw [plus_minus d v m t,amp_add η v]
  ring

theorem product (η : IsPrimitiveRoot ξ (period u.toFinset)) (d : u.Nodup) (v : legal u)
    (X Y : Device) (S : Mask) (a : ℕ → ℕ) :
    view u ξ (star X Y) S a = view u ξ X S a * view u ξ Y S a := by
  rw [view]
  simp only [convolution d,Rat.cast_sum,Rat.cast_mul,sum_mul]
  rw [sum_comm]
  exact (sum_congr rfl fun _ m => swap η d v X Y S a m).trans
    (sum_mul _ _ _).symm

def mult (t : ℚ) (X : Device) := times (fixed t) X
def complement (X : Device) := plus pin (minus X)

theorem mult_at (d : u.Nodup) (t : ℚ) (X : Device) (S : Mask) (e : Index) :
    value (mult t X) u S e = t * value X u S e := by
  rw [value,mult,times_score,fixed_score d,value]

theorem complement_at (t : e.support ⊆ u.toFinset) (X : Device) (S : Mask) :
    value (complement X) u S e = (if e = 0 then 1 else 0) - value X u S e := by
  rw [value,complement,plus_score,minus_score,←value,pin_score t,sub_eq_add_neg,value]

theorem multiply (d : u.Nodup) (t : ℚ) (X : Device) (S : Mask) (a : ℕ → ℕ) :
    view u ξ (mult t X) S a = (t : ℂ) * view u ξ X S a := by
  simp only [view,mult_at d,Rat.cast_mul,mul_assoc,mul_sum]

theorem one (d : u.Nodup) (v : legal u) (S : Mask) (a : ℕ → ℕ) :
    view u ξ pin S a = 1 := by
  rw [view,sum_eq_single_of_mem 0 (zero_mem d v),pin_score (by simp)]
  · simp [amp_zero]
  intro e t n
  rw [pin_score ((opts_iff d).mp t).1]
  simp [n]

theorem negate (d : u.Nodup) (v : legal u) (X : Device) (S : Mask) (a : ℕ → ℕ) :
    view u ξ (complement X) S a = 1 - view u ξ X S a := by
  rw [←one (ξ:=ξ) d v S a,view,view,view,←sum_sub_distrib]
  apply sum_congr rfl
  intro e t
  rw [complement_at ((opts_iff d).mp t).1,pin_score ((opts_iff d).mp t).1,Rat.cast_sub,sub_mul]

end
end Erdos1189.Orbit
