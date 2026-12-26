import Erdos1189.HankelDevice
import Erdos1189.OrbitWitness
namespace Erdos1189.Packed
open Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}
variable {F : Device → Device} {P : Readout → Readout} {M N : Readout}

/-! Two types of compression. The exponent tape has alphabet size
twice the modulus. The final membership tape has two letters. -/

def alphabet (i : ℕ) := range 2 ×ˢ digit i
def binarySet (_ : ℕ) := range 2

def sound (u : List ℕ) (k x : ℕ) (F : Device → Device) :=
  Hankel.contract alphabet u (fun _ => (0,0)) k (2*x) F

def short (u : List ℕ) (k : ℕ) (P : Readout → Readout) :=
  Hankel.contract binarySet u (fun _ => 0) k 2 P

theorem compressors (d : u.Nodup) (v : legal u) (b : ∀ i ∈ u, i ≤ x)
    (y : 1 ≤ x) (k : ℕ) :
    (∃ F, sound u k x F) ∧ (∃ P, short u k P) := by
  constructor
  · refine Hankel.provider d k ?_ ?_ (by omega)
    · intro i m
      simp [alphabet,digit,Orbit.size v m]
    intro i m
    simpa [alphabet,digit] using Nat.mul_le_mul_left 2 (b i m)
  exact Hankel.provider d k (by simp [binarySet]) (by simp [binarySet]) (by decide)

theorem legal_letter (d : u.Nodup) (S : Mask) (t : e ∈ opts digit u) :
    accepts alphabet u (Indicator.letter S e) := by
  intro i m
  rw [alphabet,mem_product]
  refine ⟨?_,((opts_iff d).mp t).2 _ m⟩
  rw [mem_range]
  simp only [Indicator.letter,bits]
  split <;> decide

theorem binary_letter (u : List ℕ) (S : Mask) :
    accepts binarySet u (bits S) := by
  intro i _
  rw [binarySet,mem_range,bits]
  split <;> decide

theorem small_charge (b : S.card ≤ k) (p : ∀ i ∈ u, i ∉ S → e i = 0) :
    Hankel.cost (fun _ => (0,0)) (Indicator.letter S e) u ≤ k := by
  apply Hankel.limit_cost S b
  intro i t f
  simp [Indicator.letter,bits,f,p i t f]

theorem valid (d : u.Nodup) (b : S.card ≤ k) (q : short u k P) (M : Readout) :
    Register.score (P M) u (bits S) = Register.score M u (bits S) := by
  rw [Hankel.preserves d q M (binary_letter u S)]
  apply ite_eq_left
  apply Hankel.limit_cost S b
  intro i _ f
  simp [bits,f]

end
end Erdos1189.Packed
