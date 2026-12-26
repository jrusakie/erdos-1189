import Erdos1189.OrbitForget
import Erdos1189.HankelDevice
namespace Erdos1189.Rotation
open Finset Erdos1189.Register Erdos1189.Grid
open Erdos1189.Orbit
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A : Finset ℕ} {a z g : ℕ → ℕ}
    {F : Machine K ℕ → Machine K ℕ} {M N : Machine K ℕ}

/-! Universal and existential quantification by products of rotations.
The field can be binary, even at sites of even order. The letter 0
is absent, and a positive letter is one plus the mark. -/

def alphabet (i : ℕ) := range (i+1)

def encode (S : Finset ℕ) (a : ℕ → ℕ) (i : ℕ) := if i ∈ S then a i % i + 1 else 0

def evalAt (M : Machine K ℕ) (u : List ℕ) (S : Finset ℕ) (a : ℕ → ℕ) :=
  score M u (encode S a)

def showBit (K : Type) [Field K] (P : Prop) : K := if P then 1 else 0

theorem and_bit (P Q : Prop) :
    showBit K P * showBit K Q = showBit K (P ∧ Q) := by
  by_cases h : P <;> simp [showBit,h]

theorem not_bit (P : Prop) : 1 + -showBit K P = showBit K (¬P) := by
  by_cases h : P <;> simp [showBit,h]

theorem ok_letters (v : legal u) (S : Finset ℕ) (a : ℕ → ℕ) :
    accepts alphabet u (encode S a) := by
  intro i t
  have l := Nat.mod_lt (a i) (Orbit.size v t)
  rw [alphabet,mem_range,encode]
  split <;> omega

theorem occupied (s : S ⊆ u.toFinset) (a : ℕ → ℕ) :
    u.toFinset.filter (fun i => encode S a i ≠ 0) = S := by
  ext i
  simp [encode]
  exact fun q => List.mem_toFinset.mp (s q)

def faithful (u : List ℕ) (k : ℕ) (F : Machine K ℕ → Machine K ℕ) :=
  ∀ M S a, S ⊆ u.toFinset → S.card ≤ k → evalAt (F M) u S a = evalAt M u S a

theorem fidelity (d : u.Nodup) (v : legal u)
    (c : Hankel.contract alphabet u (fun _ => 0) k (x+1) F) : faithful u k F := by
  intro M S a s b
  rw [evalAt,evalAt,Hankel.preserves d c M (ok_letters v S a),ite_eq_left]
  exact Hankel.limit_cost _ b (fun i _ h => by simp [encode,h])

def flip (M : Machine K ℕ) :=
  plus (allOf K (fun (_ : ℕ) (_ : ℕ) => True)) (minus M)

theorem flipping (M : Machine K ℕ) (u : List ℕ) (S : Finset ℕ) (a : ℕ → ℕ) :
    evalAt (flip M) u S a = 1 + - evalAt M u S a := by
  simp [evalAt,flip,plus_score,all_score,minus_score]

def start (F : Machine K ℕ → Machine K ℕ) :=
  F (flip (allOf K (fun _ (t : ℕ) => t ≠ 1)))

theorem starting (f : faithful u k F) (s : S ⊆ u.toFinset) (b : S.card ≤ k) (a : ℕ → ℕ) :
    evalAt (start F) u S a = showBit K (success S a) := by
  have y : (∀ i ∈ u, encode S a i ≠ 1) ↔ ¬success S a := by
    constructor
    · rintro e ⟨i,m,l⟩
      exact e i (List.mem_toFinset.mp (s m)) (by simp [encode,m,Nat.mod_eq_zero_of_dvd l])
    intro e i _ t
    by_cases q : i ∈ S
    · apply e
      exact ⟨i,q,Nat.dvd_of_mod_eq_zero (by simpa [encode,q] using t)⟩
    simp [encode,q] at t
  rw [start,f _ _ _ s b,flipping,evalAt,all_score]
  simp only [y]
  by_cases l : success S a <;> simp [showBit,l]

end
end Erdos1189.Rotation
