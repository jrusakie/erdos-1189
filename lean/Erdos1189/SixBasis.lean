import Erdos1189.Stable
import Erdos1189.Six

/-! The three generators learned at any height at least 24 in budget six. -/
namespace Erdos1189.Small
open Finset Grid Transport

def threeGenerators : Collection := {twelve, leftSix, six}

theorem three_rep {x : ℕ} (u : 24 ≤ x) : Represents 6 x threeGenerators := by
  constructor
  · intro A h
    have d : ∀ a ∈ A, a ≤ 24 := (by decide : ∀ B ∈ threeGenerators, ∀ b ∈ B, b ≤ 24) _ h
    refine ⟨?_,(by decide : ∀ B ∈ threeGenerators, B.card ≤ 6) _ h,fun a m => (d a m).trans u⟩
    simp only [threeGenerators,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact first_critical.1
    · exact okLeft
    · exact ok6
  · rintro A ⟨w,c,_⟩
    obtain ⟨B,s,h⟩ := reduce_to_irreducible w
    have cap := (card_le_card s).trans c
    suffices ∃ G ∈ threeGenerators, Leads G B by
      obtain ⟨_,m,l⟩ := this
      exact ⟨_,m,l.trans (sub_leads s)⟩
    rcases cap.eq_or_lt with e|e
    · have a := six_upper h e
      simp only [fourSix,mem_insert,mem_singleton] at a
      rcases a with rfl|rfl|rfl|rfl
      · exact ⟨leftSix,by decide,sub_leads Subset.rfl⟩
      · exact ⟨six,by decide,sub_leads Subset.rfl⟩
      · exact ⟨six,by decide,shift_match (by decide) (by decide)⟩
      · exact ⟨six,by decide,shift_match (by decide) (by decide)⟩
    · have l := bounded_core h (by omega : B.card ≤ 5) (by decide : 3*2^(5-3) ≤ 35)
      rcases gaps h l with rfl|⟨t,_⟩|⟨_,f⟩
      · exact ⟨twelve,by decide,sub_leads Subset.rfl⟩
      · exact False.elim ((by decide : ¬24 ≤ 3*2^(5-3))
          (test h (k:=5) (by omega) (divides_period t)))
      · omega

theorem three_minimal : basis threeGenerators = threeGenerators := by
  have n : ∀ A ∈ threeGenerators, ∀ B ∈ threeGenerators, B ≠ A →
      ∃ S ∈ ({twelve,leftSix,six,{3},{2,4}} : Collection), S ⊆ B ∧ (lower S A).card < S.card := by
    decide +kernel
  ext A
  refine ⟨fun h => (mem_basis.mp h).1,fun a => mem_basis.mpr ⟨a,?_⟩⟩
  intro B b m
  by_cases e : B = A
  · rw [e]; exact sub_leads Subset.rfl
  obtain ⟨S,_,s,l⟩ := n _ a _ b e
  exact False.elim (l.not_ge (m S (mem_powerset.mpr s)))

theorem three_gen {k x : ℕ} (b : 6 ≤ k) (h : 24 ≤ x) :
    through (generators k x).1 6 = threeGenerators := by
  rw [through_gen b,generators_ok (three_rep h),three_minimal]

theorem four_rounds {x : ℕ} (u : 24 ≤ x) : generators 6 x = (threeGenerators,4) := by
  rw [generators_ok (three_rep u),three_minimal]
  have e : threeGenerators.card = 3 := by decide
  rw [e]

end Erdos1189.Small
