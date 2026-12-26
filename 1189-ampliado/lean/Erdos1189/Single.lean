import Erdos1189.Adaptive
import Erdos1189.Small

/-! Sometimes a single covering set and a single losing set suffice,
without even a rank-table calculation. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A U : Mask} {d k x q : ℕ}

theorem one_pair (sub : A ⊆ U) (cap : ∀ a ∈ A, a ∣ q) :
    Screen k U {A} {U.erase q} := by
  intro B o
  refine ⟨_,mem_singleton_self _,?_⟩
  by_cases m : q ∈ B
  · have no : ¬A ⊆ B := fun h =>
      o.2.2 ⟨A,mem_singleton_self _,sub_leads h⟩
    obtain ⟨d,a,n⟩ := not_subset.mp no
    have ne : d ≠ q := by rintro rfl; contradiction
    exact (shift_match n (cap d a)).trans (sub_leads
      (insert_subset (mem_erase.mpr ⟨ne,sub a⟩) (erase_subset_erase q o.1)))
  · exact sub_leads (subset_erase.mpr ⟨o.1,m⟩)

theorem one_negative (v : ∀ a ∈ U, 1 < a)
    (w : IsCoveringSet A) (s : A ⊆ U) (lt : A.card < k) (t : ∀ d ∈ A, d ∣ q)
    (loss : ¬ IsCoveringSet (U.erase q)) :
    ¬∃ S ⊆ U, IsIrreducibleCoveringSet S ∧ S.card = k := by
  apply (screen_exact v).mpr
  exact ⟨{A},{U.erase q},by simpa [Positive] using And.intro w lt,
    by simpa [Negative] using And.intro (show ∀ d ∈ U.erase q, 1 < d from
      fun _ h => v _ (mem_of_mem_erase h)) loss,one_pair s t⟩

end Erdos1189.Transport
namespace Erdos1189.Small
open Finset Grid Transport

def U23 : Mask := {2,3,4,6,8,9,12,16,18}

theorem wall23 : ¬ IsCoveringSet (U23.erase 12) := by
  intro h
  obtain ⟨B,s,r⟩ := reduce_to_irreducible h
  have no9 := excluded_power r s Nat.prime_three (by decide : 0 < 2) (by decide)
  have no16 := excluded_power r s Nat.prime_two (by decide : 0 < 4) (by decide)
  have t : B ⊆ ({2,3,4,6,8} : Mask) := by
    have step : (U23.erase 12).filter (fun d => ¬3^2 ∣ d ∧ ¬2^4 ∣ d) ⊆
        ({2,3,4,6,8} : Mask) := by decide
    exact fun d m => step (mem_filter.mpr ⟨s m,fun e => no9 (e.trans (divides_period m)),
      fun e => no16 (e.trans (divides_period m))⟩)
  have no8 := excluded_power r t Nat.prime_two (by decide : 0 < 3) (by decide)
  have z : B ⊆ ({2,3,4,6,8} : Mask).filter (fun d => ¬2^3 ∣ d) :=
    fun d m => mem_filter.mpr ⟨t m,fun e => no8 (e.trans (divides_period m))⟩
  have small : (({2,3,4,6,8} : Mask).filter (fun d => ¬2^3 ∣ d)).card < 5 := by decide
  exact small.not_ge ((at_least_five r).trans (card_le_card z))

theorem pool23 : pool 23 = U23 := by decide +kernel

theorem pair23 {k : ℕ} (h : 5 < k) :
    ¬∃ S ⊆ U23, IsIrreducibleCoveringSet S ∧ S.card = k :=
  one_negative (by decide) first_critical.1 (by decide)
    ((by decide : twelve.card ≤ 5).trans_lt h) (by decide) wall23

end Erdos1189.Small
