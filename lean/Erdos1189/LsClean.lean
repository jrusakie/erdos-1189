import Erdos1189.LmBuild

/-! Interpretation of the comparison filter on the original integer line. -/
namespace Erdos1189.Sieved.Meter.Spare
open Finset Grid Fixed
open scoped Classical
noncomputable section

def Independent (D : Mask) (a : Grid.Choice) : Prop :=
  ∀ d ∈ D, ∀ e ∈ D, e ≠ d →
    ¬ (∀ z : ℤ, z ≡ a d [ZMOD d] → z ≡ a e [ZMOD e])

variable {D : Mask} {d e : ℕ} {a : Grid.Choice}

theorem contained :
    (∀ z : ℤ, z ≡ a d [ZMOD d] → z ≡ a e [ZMOD e]) ↔
      e ∣ d ∧ a d ≡ a e [MOD e] := by
  constructor
  · intro h
    have r := h _ (Int.ModEq.refl _)
    have t : (a d : ℤ) + d ≡ a d [ZMOD d] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by simp))
    have v := Int.modEq_iff_dvd.mp (r.trans (h _ t).symm)
    exact ⟨Int.natCast_dvd.mp (by simpa using v), Int.natCast_modEq_iff.mp r⟩
  rintro ⟨u,v⟩ z w
  exact (w.of_dvd (by exact_mod_cast u)).trans (Int.natCast_modEq_iff.mpr v)

theorem clear_iff (p : ∀ i ∈ D, 1 < i) : Clear D a ↔ Independent D a := by
  constructor
  · intro h d m e n y u
    obtain ⟨t,z⟩ := contained.mp u
    exact h d m e n (lt_of_le_of_ne (Nat.le_of_dvd (Nat.zero_lt_one.trans (p d m)) t) y) t z
  intro h d m e n s t z
  exact h d m e n s.ne (contained.mpr ⟨t,z⟩)

theorem must_pass (p : IsIrreducibleCoveringSet D)
    (w : ∀ z : ℤ, ∃ d ∈ D, z ≡ a d [ZMOD d]) : Independent D a := by
  intro d m e n y h
  refine p.2 _ (erase_ssubset m) ⟨fun i u => p.1.1 i (mem_of_mem_erase u),
    fun i => a i,fun z => ?_⟩
  obtain ⟨i,u,v⟩ := w z
  by_cases t : i = d
  · subst i
    exact ⟨e,mem_erase.mpr ⟨y,n⟩,h _ v⟩
  exact ⟨i,mem_erase.mpr ⟨t,u⟩,v⟩

end
end Erdos1189.Sieved.Meter.Spare
