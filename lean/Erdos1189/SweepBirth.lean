import Erdos1189.SweepWindow
/-! Entry heights from maximal powers. One and the same small prime works for every prefix. -/
namespace Erdos1189.Sweep
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

def stock (k x : ℕ) :=
  (Icc 2 x).filter fun d => ∀ p ∈ d.primeFactors, p ≤ k ∧ p^(d.factorization p+1) ≤ x

theorem proper (k x : ℕ) (i : ℕ) (m : i ∈ stock k x) : 1 < i :=
  (mem_Icc.mp (mem_filter.mp m).1).1

theorem growth (k : ℕ) {y : ℕ} (h : x ≤ y) : stock k x ⊆ stock k y := by
  intro i m
  obtain ⟨u,v⟩ := mem_filter.mp m
  obtain ⟨l,r⟩ := mem_Icc.mp u
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l,r.trans h⟩,fun p a => ⟨(v p a).1,(v p a).2.trans h⟩⟩

theorem present (h : IsIrreducibleCoveringSet S) (t : S.card ≤ k)
    (l : ∀ i ∈ S, i ≤ x) : S ⊆ stock k x := by
  intro i m
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1.1 _ m,l _ m⟩,fun p s => ?_⟩
  obtain ⟨q,b,u⟩ := Nat.mem_primeFactors.mp s
  have z := q.factorization_pos_of_dvd u b
  have y : p^i.factorization p ∣ period S := (Nat.ordProj_dvd i p).trans (divides_period m)
  exact ⟨(prime_multiplicity h q z y).trans ((card_le_card (filter_subset _ _)).trans t),
         power_bound h q z y l⟩

def characteristic (k : ℕ) := Modular.prime (k^2)

theorem sizes (k : ℕ) : (characteristic k).Prime ∧ k < characteristic k ∧
    characteristic k ≤ 2 * max 1 k := by
  have t := Modular.prime_spec (k^2)
  rw [Nat.sqrt_eq' k] at t
  exact t

theorem sized (k : ℕ) : Fact (characteristic k).Prime := Modular.prime_fact (k^2)

attribute [instance] sized

theorem permitted (k x : ℕ) : (period (stock k x) : ZMod (characteristic k)) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  intro w
  have q := (sizes k).1
  obtain ⟨i,m,a,_⟩ := Grid.power_witness (proper k x)
    (Nat.mem_primeFactors.mpr ⟨q,w,period_ne (proper k x)⟩)
  exact (not_le.mpr (sizes k).2.1) ((mem_filter.mp m).2 _ a).1

end Erdos1189.Sweep
