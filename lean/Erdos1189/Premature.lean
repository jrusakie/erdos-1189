import Erdos1189.ProofPair
import Erdos1189.Single

/-! Regression for the order of the two reductions.
Keeping only the divisibility maxima *between* two short certificates
can destroy all solutions, even in a divisor-closed pool. -/
namespace Erdos1189.Small
open Finset Grid Transport

def window72 : Mask := {2,3,4,6,8,9,12,18,24,36}
def six : Mask := {2,4,6,8,12,24}
def a6 : ℕ → ℕ
  | 2 => 1 | 4 => 0 | 6 => 2 | 8 => 6 | 12 => 10 | 24 => 18 | _ => 0
def after5 := window72.erase 12
def after6 := after5.erase 24

theorem ok6 : IsCoveringSet six := by
  apply (Grid.period_iff (U:=six) (by decide) (Subset.refl _)).mp
  refine ⟨a6,?_,?_⟩
  · unfold Grid.Regular; decide
  · unfold Grid.Solves
    rw [show period six = 24 by decide]
    decide +kernel

theorem irr6 : IsIrreducibleCoveringSet six := by
  apply certify ok6
  intro A s i l
  have b : A.card ≤ 5 := by rw [show six.card = 6 by decide] at l; omega
  have no8 : ¬ 2^3 ∣ period A := by
    intro g
    have m : 24 ∈ A := forced_power i s Nat.prime_two (by decide : 0 < 3) g
      (by decide) (by decide)
    exact (by decide : ¬24 ≤ 3 * 2^(5-3)) (test i b (divides_period m))
  have t : A ⊆ six.filter (fun d => ¬2^3 ∣ d) :=
    fun d m => mem_filter.mpr ⟨s m,fun h => no8 (h.trans (divides_period m))⟩
  exact (by decide : ¬5 ≤ (six.filter fun d => ¬2^3 ∣ d).card)
    ((at_least_five i).trans (card_le_card t))

private theorem special {C U B : Mask} {q : ℕ} (v : ∀ i ∈ U, 1 < i)
    (s : B ⊆ U) (t : ∀ d ∈ B, d ∣ q) (g : Leads C B)
    (l : (lower C (U.erase q)).card < C.card) :
    maxima U {C} = {U.erase q} := by
  have all (D : Mask) (d : D ⊆ U) (h : ¬blockedBy {C} D) : Leads D (U.erase q) := by
    have o : OpenAt D.card U {B} D := by
      refine ⟨d,rfl,?_⟩
      rintro ⟨A,m,a⟩
      rw [mem_singleton.mp m] at a
      exact h ⟨_,mem_singleton_self _,g.trans a⟩
    obtain ⟨E,e,u⟩ := one_pair s t D o
    rwa [mem_singleton.mp e] at u
  have n : ¬blockedBy {C} (U.erase q) := by
    rintro ⟨A,m,a⟩
    rw [mem_singleton.mp m] at a
    exact l.not_ge (a _ (mem_powerset.mpr Subset.rfl))
  ext D
  rw [mem_maxima,mem_singleton]
  constructor
  · intro e
    exact (e.2.2 _ (erase_subset _ _) n (all _ e.1 e.2.1)).symm
  · rintro rfl
    exact ⟨erase_subset _ _,n,fun A a h u =>
      (all A a h).antisymm u (fun i m => v i (a m))⟩

theorem first_only : maxima window72 {twelve} = {after5} :=
  special (B:=twelve) (q:=12) (by decide) (by decide) (by decide)
    (sub_leads Subset.rfl) (by decide)

theorem second_only : maxima after5 {six} = {after6} :=
  special (B:=shift six 12 3) (q:=24) (by decide) (by decide) (by decide)
    (shift_match (by decide) (by decide)) (by decide)

theorem premature :
    Positive 8 {twelve,six} ∧
    (∃ A ⊆ window72, IsIrreducibleCoveringSet A ∧ A.card = 8) ∧
    maxima window72 {twelve} = {after5} ∧ maxima after5 {six} = {after6} ∧
    ¬∃ A ⊆ after6, IsIrreducibleCoveringSet A ∧ A.card = 8 := by
  refine ⟨?_,⟨eight,by decide,irr8,by decide⟩,first_only,second_only,?_⟩
  · intro C m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact ⟨first_critical.1,by decide⟩
    · exact ⟨irr6.1,by decide⟩
  · rintro ⟨A,s,i,c⟩
    have e := eq_of_subset_of_card_le s (by rw [c]; decide)
    subst A
    exact i.2 seven ⟨by decide,by decide⟩ ok7

end Erdos1189.Small
