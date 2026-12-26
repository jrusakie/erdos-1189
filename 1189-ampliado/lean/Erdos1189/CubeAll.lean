import Erdos1189.CubeMinor
import Erdos1189.CycleAnswer
/-! One matrix suffices simultaneously for all smaller budgets and all subpools. -/
namespace Erdos1189.Phase
open Finset Erdos1189.Span
variable {K : Type} [Field K] {Z : Type} {ξ : K} {u v : List ℕ} {S T U : Finset ℕ}
    {L k m i j n r d z : ℕ} {b c : Index} {l : List Z} {x y w : Chain K Z}

open Grid

theorem increase {a : Z → ℕ → K} (t : j ≤ r) (v : certificate a k u j) :
    certificate a k u r := by
  have s : columns a k u j ⊆ columns a k u r := by
    rintro x ⟨b,h,y,e⟩
    exact ⟨b,h,fun i z => (y i z).trans t,e⟩
  exact Submodule.span_mono s v

theorem at_least (p : 0 < L) (v : ∀ i ∈ U, i ∣ L) (t : k ≤ r) :
    rejects L k r (U.sort (· ≤ ·)) = true ↔
      ¬∃ S ⊆ U, S.card ≤ k ∧ Possible (range L) S := by
  refine ⟨partial_test p v,fun h => ?_⟩
  have w := (full p v).mpr h
  have q := Complex.isPrimitiveRoot_exp L p.ne'
  rw [rank_iff p q (sort_nodup _ _)] at w ⊢
  exact increase t w

def master (U : Mask) (k : ℕ) := matrix (period U) k k (U.sort (· ≤ ·))

theorem test_pool (s : S ⊆ U) (t : j ≤ k) :
    block (master U k) S j = rejects (period U) j k (S.sort (· ≤ ·)) := by
  have g : (S.sort (· ≤ ·)).toFinset ⊆ (U.sort (· ≤ ·)).toFinset := by
    simpa only [sort_toFinset] using s
  simpa only [master,sort_toFinset] using
    block_eq (L:=period U) (r:=k) (sort_nodup _ _) (sort_nodup _ _) g t

theorem blocks (v : ∀ i ∈ U, 1 < i) (s : S ⊆ U) (t : j ≤ k) :
    block (master U k) S j = true ↔
      ¬∃ T ⊆ S, T.card ≤ j ∧ IsCoveringSet T := by
  rw [test_pool s t,at_least (Nat.pos_of_ne_zero (period_ne v))
    (fun _ m => divides_period (s m)) t]
  exact not_congr (exists_congr fun T => and_congr_right fun q =>
    and_congr_right fun _ => period_iff v (q.trans s))

theorem irreducible (v : ∀ i ∈ U, 1 < i) (s : S ⊆ U) (t : j ≤ k)
    (e : S.card = j) (p : 0 < j) :
    IsIrreducibleCoveringSet S ↔
      block (master U k) S j = false ∧ block (master U k) S (j-1) = true := by
  rw [← Bool.not_eq_true,blocks v s t,not_not,blocks v s ((Nat.sub_le ..).trans t)]
  constructor
  · rintro ⟨c,h⟩
    refine ⟨⟨S,Subset.rfl,e.le,c⟩,?_⟩
    rintro ⟨T,q,w,r⟩
    exact h T ⟨q,fun a => by have := card_le_card a; omega⟩ r
  · rintro ⟨⟨T,q,_,c⟩,h⟩
    have d : S ⊆ T := by
      by_contra n
      have u := card_lt_card (show T ⊂ S from ⟨q,n⟩)
      exact h ⟨T,q,by omega,c⟩
    refine ⟨(Subset.antisymm q d) ▸ c,fun A l y => ?_⟩
    have u := card_lt_card l
    exact h ⟨A,l.1,by omega,y⟩
end Erdos1189.Phase
