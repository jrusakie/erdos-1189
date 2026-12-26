import Erdos1189.PrimeElimination
import Erdos1189.PeriodScale
import Erdos1189.OnlyShort
import Mathlib.NumberTheory.Bertrand
/-! An explicit prime field of size at most twice the square root scale. -/
namespace Erdos1189.Modular
open Finset Erdos1189.Span Erdos1189.Row Erdos1189.Phase
variable {R K : Type} [Field R] [Field K] {L k m i j n r d p : ℕ} {S T U D : Finset ℕ}
    {u : List ℕ} {b c e : Index} {ξ : K} {C : Col} {F : List Col}

open Grid Transport.Direct
variable {x : ℕ}

theorem prime_box (x : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.sqrt x < p ∧ p ≤ 2 * max 1 (Nat.sqrt x) := by
  obtain ⟨p,h,q,t⟩ := Nat.exists_prime_lt_and_le_two_mul (max 1 (Nat.sqrt x)) (by omega)
  exact ⟨p,h,lt_of_le_of_lt (le_max_right _ _) q,t⟩

def prime (x : ℕ) : ℕ :=
  ((List.range (2 * max 1 (Nat.sqrt x) + 1)).find? (fun p =>
    decide (p.Prime ∧ Nat.sqrt x < p ∧ p ≤ 2 * max 1 (Nat.sqrt x)))).getD 2

theorem prime_spec (x : ℕ) :
    Nat.Prime (prime x) ∧ Nat.sqrt x < prime x ∧ prime x ≤ 2 * max 1 (Nat.sqrt x) :=
  by
    unfold prime
    cases t : (List.range (2 * max 1 (Nat.sqrt x) + 1)).find? (fun p =>
        decide (p.Prime ∧ Nat.sqrt x < p ∧ p ≤ 2 * max 1 (Nat.sqrt x))) with
    | none =>
      obtain ⟨p,h,q,v⟩ := prime_box x
      have a := List.find?_eq_none.mp t p (List.mem_range.mpr (Nat.lt_succ_of_le v))
      simp [h,q,v] at a
    | some p =>
      have a := List.find?_some t
      exact of_decide_eq_true a

/-- Even the default branch returns a prime. This instance, used by field
arithmetic in the evaluator, needs no existence theorem. Bertrand is
needed separately for the bound on the characteristic. -/
theorem prime_fact (x : ℕ) : Fact (prime x).Prime := by
  constructor
  unfold prime
  cases t : (List.range (2 * max 1 (Nat.sqrt x) + 1)).find? (fun p =>
      decide (p.Prime ∧ Nat.sqrt x < p ∧ p ≤ 2 * max 1 (Nat.sqrt x))) with
  | none => exact Nat.prime_two
  | some p =>
    have a := List.find?_some t
    exact (of_decide_eq_true a).1

attribute [instance] prime_fact

theorem bad_primes (h : Nat.Prime p) :
    p ∣ period (pool x) ↔ p ≤ Nat.sqrt x := by
  constructor
  · intro v
    obtain ⟨d,a,m,_⟩ := Grid.power_witness (pool_labels x)
      (Nat.mem_primeFactors.mpr ⟨h,v,period_ne (pool_labels x)⟩)
    exact Nat.le_sqrt'.mpr ((mem_filter.mp a).2 p m)
  · intro q
    have e := Nat.le_sqrt'.mp q
    have z : p ≤ x := (Nat.le_self_pow (by decide : 2 ≠ 0) p).trans e
    apply divides_period
    simp only [pool,mem_filter,mem_Icc,Nat.Prime.primeFactors h,mem_singleton]
    exact ⟨⟨h.two_le,z⟩,by simpa using e⟩

theorem good (x : ℕ) : (period (pool x) : ZMod (prime x)) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff,bad_primes (prime_spec x).1]
  exact not_le.mpr (prime_spec x).2.1

end Erdos1189.Modular
