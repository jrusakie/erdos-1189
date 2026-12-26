import Erdos1189.Simpson
open Finset
namespace Erdos1189
theorem restricted_iff {M : Finset ℕ} (hm : ∀ m ∈ M, 1 < m) :
    IsCoveringSet M ↔ ∃ a : M → ℤ, ∀ z : ℤ, ∃ d : M, z ≡ a d [ZMOD d.val] := by
  constructor
  · rintro ⟨_, a, ha⟩
    refine ⟨fun d => a d.val, fun z => ?_⟩
    obtain ⟨d,hd,hz⟩ := ha z
    exact ⟨⟨d,hd⟩,hz⟩
  · rintro ⟨a, ha⟩
    refine ⟨hm, fun d => if h : d ∈ M then a ⟨d,h⟩ else 0, fun z => ?_⟩
    obtain ⟨d,hz⟩ := ha z
    exact ⟨d, d.property, by simpa only [dite_eq_left d.property] using hz⟩

theorem fresh_iff (M : Finset ℕ) :
    IsIrreducibleCoveringSet M ↔ IsCoveringSet M ∧ ∀ d ∈ M,
      ∀ a : M.erase d → ℤ, ∃ z : ℤ, ∀ m : M.erase d, ¬ z ≡ a m [ZMOD m.val] := by
  constructor
  · rintro ⟨h, hir⟩
    refine ⟨h, fun d hd a => ?_⟩
    by_contra! hbad
    exact hir _ (erase_ssubset hd) ((restricted_iff
      (fun m (h' : m ∈ M.erase d) => h.1 m (mem_erase.mp h').2)).mpr ⟨a, hbad⟩)
  · rintro ⟨h,hfresh⟩
    refine ⟨h, fun N hN hcov => ?_⟩
    obtain ⟨d,hd,hn⟩ := exists_of_ssubset hN
    obtain ⟨a,ha⟩ := hcov.2
    obtain ⟨z,hz⟩ := hfresh d hd (fun m => a m.val)
    obtain ⟨m,hm,he⟩ := ha z
    exact hz ⟨m, (subset_erase.mpr ⟨hN.1,hn⟩) hm⟩ he

end Erdos1189
