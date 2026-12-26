import Erdos1189.OrbitGates
namespace Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}

/-! Universal disjunction on an averaged Boolean array. The degree
equals a single label, even when the period is very large. -/

def exclude (X : Device) : ℕ → Device
  | 0 => pin
  | n+1 => star (exclude X n) (complement (mult ((n+1 : ℕ) : ℚ)⁻¹ X))

def anyOf (i : ℕ) (G X : Device) := complement (exclude (collect i G X) i)

def flag (P : Prop) : ℂ := if P then 1 else 0

def notch (w : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => notch w n * (1-((n+1 : ℕ) : ℂ)⁻¹*w)

theorem exclusion (η : IsPrimitiveRoot ξ (period u.toFinset)) (d : u.Nodup) (v : legal u)
    (X : Device) (S : Mask) (a : ℕ → ℕ) (n : ℕ) :
    view u ξ (exclude X n) S a = notch (view u ξ X S a) n := by
  induction n with
  | zero => exact one d v _ _
  | succ n ih =>
    rw [exclude,product η d v,negate d v,multiply d,ih,Rat.cast_inv,Rat.cast_natCast,notch]

theorem none_test (n : ℕ) : notch 0 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [notch,ih]

theorem some_test (m : 0 < j) (t : j ≤ n) : notch (j : ℂ) n = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [notch]
    rcases t.eq_or_lt with rfl|b
    · rw [inv_mul_cancel₀ (by exact_mod_cast m.ne'),sub_self,mul_zero]
    rw [ih (Nat.le_of_lt_succ b),zero_mul]

theorem any_test (n : ℕ) (P : ℕ → Prop) :
    1 - notch (∑ j ∈ range n, flag (P j)) n = flag (∃ j ∈ range n, P j) := by
  have t := card_filter_le (range n) P
  rw [card_range] at t
  have h : 0 < ((range n).filter P).card ↔ ∃ j ∈ range n, P j := by
    simp [card_pos,Finset.Nonempty]
  simp only [flag,sum_boole]
  by_cases a : ∃ j ∈ range n, P j
  · rw [some_test (h.mpr a) t,sub_zero,ite_eq_left a]
  have z := Nat.eq_zero_of_not_pos (mt h.mp a)
  rw [z,Nat.cast_zero,none_test,sub_self,ite_eq_right a]

theorem disjunction (η : IsPrimitiveRoot ξ (period u.toFinset)) (d : u.Nodup) (v : legal u)
    {G : Device} (f : ℕ → (ℕ → ℕ)) (P : ℕ → Prop)
    (g : view u ξ (collect i G X) S a = ∑ t ∈ range i, view u ξ X S (f t))
    (p : ∀ t ∈ range i, view u ξ X S (f t) = flag (P t)) :
    view u ξ (anyOf i G X) S a = flag (∃ t ∈ range i, P t) := by
  rw [anyOf,negate d v,exclusion η d v,g,sum_congr rfl p,any_test]

theorem flag_not (P : Prop) : 1 - flag P = flag (¬P) := by
  by_cases t : P <;> simp [flag,t]

theorem flag_inj {P Q : Prop} : flag P = flag Q ↔ (P ↔ Q) := by
  by_cases t : P <;> by_cases q : Q <;> simp [flag,t,q]

end
end Erdos1189.Orbit
