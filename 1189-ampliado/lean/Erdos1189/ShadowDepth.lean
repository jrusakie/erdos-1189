import Erdos1189.ShadowAssignment
namespace Erdos1189.Barrier
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K R : Type} [Field K] [Field R] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {P : Collection}

/-! Depth needed for the simultaneous record. This is not a complexity
lower bound on the function m. -/

variable {w : Index → FieldAt k}

theorem divisor_depth (q : p.Prime) (h : 3 ≤ p) (b : p-1+p ≤ k)
    (l : 2^(p-1)*p ≤ x) (g : record k x r P w) : (p-1)/2 ≤ r := by
  by_contra! e
  have : NeZero (p-1) := ⟨by omega⟩
  have : Fact p.Prime := ⟨q⟩
  obtain ⟨f,d,n,u,v⟩ := assignment h
  have i : IsIrreducibleCoveringSet (sunSet p) :=
    erdos_1189.variants.sun p q (q.odd_of_ne_two (by omega))
  apply embedded (disjoint f q d) (move_avoids f h u v e) (puncture f q h n)
    (proper_subset q) i ((sun_bound q).trans b) _ g
  exact fun _ m => (Nat.le_of_dvd (mul_pos (pow_pos (by decide) _) q.pos)
    ((mem_sunSet q).mp m).1).trans l

theorem growing (g : record k x r P w) (t : k ≤ x) : Nat.log 2 k / 8 ≤ r := by
  by_cases a : Nat.log 2 k < 8
  · omega
  have o : k ≠ 0 := by intro j; simp [j] at a
  obtain ⟨p,q,h,v⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.log 2 k / 4) (by omega)
  have f : 2^(p-1)*p ≤ k := calc
    _ ≤ 2^(p-1)*2^p := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le)
    _ = 2^(p-1+p) := (pow_add _ _ _).symm
    _ ≤ 2^(Nat.log 2 k) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ k := Nat.pow_log_le_self _ o
  have b : p-1+p ≤ k := by
    have d : 2 ≤ 2^(p-1) := Nat.one_lt_pow (by omega) (by decide)
    have z := (Nat.mul_le_mul_right p d).trans f
    omega
  have y := divisor_depth q (by omega) b (f.trans t) g
  omega

theorem pointwise (g : caseFile k x r P w) : Nat.log 2 k / 8 ≤ r :=
  growing g.1 (le_trans (Nat.le_succ _) (size_lower (single g).2.1))

theorem catalogue (q : p.Prime) (h : 3 ≤ p)
    {w : Index → FieldAt (p-1+p)} (g : record (p-1+p) (2^(p-1)*p) r P w) :
    p-1+p ≤ 4*r+1 := by
  have b := divisor_depth q h le_rfl le_rfl g
  have e := q.odd_of_ne_two (by omega)
  obtain ⟨l,s⟩ := e
  omega

end
end Erdos1189.Barrier
