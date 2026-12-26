import Erdos1189.CodeVolume
import Erdos1189.Pivots

/-! Exact enumeration by the structural code and a single pivot tree per
candidate, with no numerical input besides the requested degree. -/
namespace Erdos1189.Catalogue
open Grid Finset Erdos1189BBMST
variable {A B : Mask} {k : ℕ}

def tests (A : Mask) := sparse (range (period A)) A zero A.card 0

theorem sound (v : ∀ d ∈ A, 1 < d) (m : B ∈ tests A) :
    B ⊆ A ∧ IsCoveringSet B := by
  obtain ⟨s,_,a,r,c,_⟩ := mem_finish.mp (sparse_sub (fun d hd => Nat.zero_lt_one.trans (v d hd)) m)
  exact ⟨s,(period_iff v s).mp ⟨a,r,c⟩⟩

theorem complete (v : ∀ d ∈ A, 1 < d) (s : B ⊆ A) (c : IsCoveringSet B) :
    ∃ T ⊆ B, T ∈ tests A := by
  obtain ⟨a,r,w⟩ := (period_iff v s).mpr c
  exact sparse_complete (mem_finish.mpr ⟨s,card_le_card s,a,r,w,by simp⟩)

theorem one_iff (A : Mask) :
    (∀ d ∈ A, 1 < d) ∧ tests A = {A} ↔ IsIrreducibleCoveringSet A := by
  constructor
  · rintro ⟨v,e⟩
    refine ⟨(sound v (show A ∈ tests A by rw [e]; exact mem_singleton_self _)).2,
      fun B s c => ?_⟩
    obtain ⟨T,sub,m⟩ := complete v s.1 c
    rw [e,mem_singleton] at m
    exact s.2 (m ▸ sub)
  · intro h
    have v := h.1.1
    have u (T : Mask) (m : T ∈ tests A) : T = A := by
      obtain ⟨s,c⟩ := sound v m
      exact Subset.antisymm s (by by_contra e; exact h.2 T ⟨s,e⟩ c)
    obtain ⟨T,_,m⟩ := complete v Subset.rfl h.1
    exact ⟨v,Subset.antisymm (fun D i => mem_singleton.mpr (u D i))
      (singleton_subset_iff.mpr ((u T m) ▸ m))⟩

def exactList (k : ℕ) : Collection :=
  (candidates k).filter fun A => A.card = k ∧ (∀ d ∈ A, 1 < d) ∧ tests A = {A}

theorem mem_exact : A ∈ exactList k ↔ IsIrreducibleCoveringSet A ∧ A.card = k := by
  rw [exactList,mem_filter,one_iff]
  exact ⟨fun h => ⟨h.2.2,h.2.1⟩,fun h => ⟨(candidates_ok k).1 h,h.2,h.1⟩⟩

theorem exact_count (k : ℕ) : (exactList k).card = irreducibleCount k := by
  have eq : (exactList k : Set Mask) =
      {A | IsIrreducibleCoveringSet A ∧ A.card = k} := Set.ext fun _ => mem_exact
  exact (Set.ncard_coe_finset _).symm.trans (congrArg Set.ncard eq)

theorem list_small (k : ℕ) : (exactList k).card ≤ (candidates k).card ∧
    (candidates k).card ≤ volume k :=
  ⟨card_le_card (filter_subset _ _),(candidates_ok k).2.2⟩

end Erdos1189.Catalogue
