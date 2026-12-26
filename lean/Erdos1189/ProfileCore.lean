import Erdos1189.ProfileRun
namespace Erdos1189.Profile
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open Transport Transport.Direct
variable {y : ℕ} {w : Index → FieldAt k} {F : Collection}
variable {f : ℕ → Mask} {Q : Mask → Prop} [DecidablePred Q] {B : Raw R} {M : List Index}
    {G : Mask} {y₀ : Index}

/-! Iterated multiplicity cut. Every admissible irreducible survives.
The fixed point is independent of the order of valid cuts. -/

def peel (U : Mask) :=
  U.filter fun i => ∀ p ∈ i.primeFactors,
    p ≤ (U.filter fun y => p^i.factorization p ∣ y).card

def prune : ℕ → Mask → Mask
  | 0,U => U
  | n+1,U => if U = peel U then U else prune n (peel U)

def core (k x : ℕ) := prune (Sweep.stock k x).card (Sweep.stock k x)

theorem fewer (U : Mask) : peel U ⊆ U := filter_subset _ _

theorem monotone (h : T ⊆ U) : peel T ⊆ peel U := by
  intro i m
  obtain ⟨z,b⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨h z,fun p a => (b _ a).trans
    (card_le_card fun _ e => mem_filter.mpr ⟨h (mem_filter.mp e).1,(mem_filter.mp e).2⟩)⟩

theorem inside_irreducible (h : IsIrreducibleCoveringSet S) : S = peel S := by
  refine Subset.antisymm ?_ (fewer _)
  intro i m
  refine mem_filter.mpr ⟨m,fun p a => ?_⟩
  obtain ⟨q,b,u⟩ := Nat.mem_primeFactors.mp a
  exact prime_multiplicity h q (q.factorization_pos_of_dvd u b)
    ((Nat.ordProj_dvd i p).trans (divides_period m))

theorem fixed_point (t : U.card ≤ n) : prune n U = peel (prune n U) := by
  induction n generalizing U with
  | zero =>
    rw [prune]
    exact (eq_of_subset_of_card_le (fewer U) (t.trans (Nat.zero_le _))).symm
  | succ n ih =>
    rw [prune]
    split
    · assumption
    · rename_i h
      exact ih (by
        have g : (peel U).card < U.card := card_lt_card
          ⟨fewer _,fun s => h (Subset.antisymm s (fewer _))⟩
        omega)

theorem interval (v : T = peel T) (s : T ⊆ U) (n : ℕ) :
    T ⊆ prune n U ∧ prune n U ⊆ U := by
  induction n generalizing U with
  | zero => exact ⟨s,Subset.rfl⟩
  | succ n ih =>
    rw [prune]
    split
    · exact ⟨s,Subset.rfl⟩
    · obtain ⟨a,b⟩ := ih (show T ⊆ peel U by exact v ▸ monotone s)
      exact ⟨a,b.trans (fewer _)⟩

theorem contained (k x : ℕ) : core k x ⊆ Sweep.stock k x :=
  (interval (T:=∅) (by simp [peel]) (empty_subset _) _).2

theorem kept (h : IsIrreducibleCoveringSet S) (t : S.card ≤ k)
    (l : ∀ i ∈ S, i ≤ x) : S ⊆ core k x :=
  (interval (inside_irreducible h) (present h t l) _).1

end Erdos1189.Profile
