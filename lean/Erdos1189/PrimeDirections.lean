import Erdos1189.PlacementDecode
import Erdos1189.PeriodScale
/-! An early stopping test using linear equations modulo the primes
in the period. Ranks are checked after discarding one anchor per prime. -/
namespace Erdos1189.Spectral
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Fibre Erdos1189.Grid
open scoped Classical
variable {K Z : Type} [Field K] {L k m j n s i r d p h : ℕ} {u : List ℕ}
    {U : Finset ℕ} {b c : Index} {ξ : K} {y z : ℕ → ℤ} {E : Index → Index → Prop}

def dot (U : Mask) (b : Index) (y : ℕ → ℤ) : ℤ := ∑ j ∈ U, (b j : ℤ) * y j

def blind (U : Mask) (E : Index → Index → Prop) (n : ℕ) (y : ℕ → ℤ) :=
  ∀ b c, E b c → (n : ℤ) ∣ dot U b y - dot U c y

def full (U : Mask) (E : Index → Index → Prop) (p h : ℕ) :=
  ∀ y : ℕ → ℤ, (p : ℤ) ∣ y h → (∀ i ∈ U, ¬p ∣ i → (p : ℤ) ∣ y i) →
    blind U E p y → ∀ i ∈ U, (p : ℤ) ∣ y i

def detects (U : Mask) (L : ℕ) (E : Index → Index → Prop) :=
  ∀ p : ℕ, Nat.Prime p → p ∣ L → ∃ h ∈ U, p^L.factorization p ∣ h ∧ full U E p h

theorem dot_add (b c : Index) (y : ℕ → ℤ) :
    dot U (b+c) y = dot U b y + dot U c y := by
  simp only [dot,Finsupp.add_apply,Nat.cast_add,add_mul,sum_add_distrib]

theorem dot_unit (v : i ∈ U) (y : ℕ → ℤ) : dot U (step i 1) y = y i := by
  simp [dot,step,Finsupp.single_apply,v,ite_mul]

theorem dot_scale (v : ∀ i ∈ U, y i = (n : ℤ) * z i) (b : Index) :
    dot U b y = (n : ℤ) * dot U b z := by
  rw [dot,dot,mul_sum]
  exact sum_congr rfl fun i a => by rw [v i a,mul_left_comm]

theorem lift_test (g : full U E p h) (e : 0 < p) (u : h ∈ U)
    (s : (↑(p^n : ℕ) : ℤ) ∣ y h)
    (m : ∀ i ∈ U, ¬p ∣ i → (↑(p^n : ℕ) : ℤ) ∣ y i)
    (a : blind U E (p^n) y) : ∀ i ∈ U, (↑(p^n : ℕ) : ℤ) ∣ y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have f : (↑(p^n : ℕ) : ℤ) ∣ (↑(p^(n+1) : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ (Nat.le_succ n))
    have v := ih (f.trans s) (fun i j r => f.trans (m i j r)) fun b c l => f.trans (a b c l)
    let z := fun i => y i / (↑(p^n : ℕ) : ℤ)
    have t : ∀ i ∈ U, y i = (↑(p^n : ℕ) : ℤ) * z i :=
      fun i k => (Int.mul_ediv_cancel' (v i k)).symm
    have l (i : ℕ) (k : i ∈ U) :
        (p : ℤ) ∣ z i ↔ (↑(p^(n+1) : ℕ) : ℤ) ∣ y i := by
      rw [show z i = _ from rfl,Int.dvd_div_iff_mul_dvd (v i k),pow_succ,Nat.cast_mul]
    have w : blind U E p z := by
      intro b c d
      have j := a b c d
      rw [pow_succ,Nat.cast_mul,dot_scale t,dot_scale t,←mul_sub] at j
      exact Int.dvd_of_mul_dvd_mul_left (by positivity) j
    intro i k
    exact (l i k).mp (g z ((l h u).mpr s) (fun i j r => (l i j).mpr (m i j r)) w i k)

end
end Erdos1189.Spectral
