import Erdos1189.Peel
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R H : Finset I} {j : J} {s : ℕ}
    {P Q : Finset (Option I)}

/-! Label blocks in a pool. Expansion is the left adjoint of packing
on the restricted universe. Partial blocks never contribute a bit. -/

def bundle (R : Finset I) : Option I → Finset I
  | none => R
  | some i => {i}

def openBlocks (R : Finset I) (P : Finset (Option I)) := P.biUnion (bundle R)

theorem ordered_pack (R : Finset I) (a : B ⊆ A) : pack R B ⊆ pack R A := by
  rintro (_|i) m
  · exact mem_none.mpr ((mem_none.mp m).trans a)
  exact mem_some.mpr ⟨a (mem_some.mp m).1,(mem_some.mp m).2⟩

theorem ordered_open (R : Finset I) (a : P ⊆ Q) : openBlocks R P ⊆ openBlocks R Q := by
  intro i h
  obtain ⟨t,m,w⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨t,a m,w⟩

theorem deflates (R B : Finset I) : openBlocks R (pack R B) ⊆ B := by
  intro i h
  obtain ⟨_|t,m,w⟩ := mem_biUnion.mp h
  · exact mem_none.mp m w
  have g : i = t := mem_singleton.mp w
  exact g.symm ▸ (mem_some.mp m).1

theorem adjunction (p : P ⊆ pack R A) :
    openBlocks R P ⊆ B ↔ P ⊆ pack R B := by
  constructor
  · intro l
    rintro (_|i) h
    · exact mem_none.mpr fun j m => l (mem_biUnion.mpr ⟨none,h,m⟩)
    exact mem_some.mpr ⟨l (mem_biUnion.mpr ⟨some i,h,mem_singleton_self _⟩),
      (mem_some.mp (p h)).2⟩
  exact fun q => (ordered_open R q).trans (deflates R B)

theorem confirms (p : P ⊆ pack R A) (n : R.Nonempty) :
    pack R (openBlocks R P) = P := by
  refine Subset.antisymm ?_ ((adjunction p).mp Subset.rfl)
  rintro (_|i) h
  · obtain ⟨i,m⟩ := n
    obtain ⟨_|j,w,q⟩ := mem_biUnion.mp (mem_none.mp h m)
    · exact w
    have e : i = j := mem_singleton.mp q
    exact ((mem_some.mp (p w)).2 (e ▸ m)).elim
  obtain ⟨h,z⟩ := mem_some.mp h
  obtain ⟨_|j,w,q⟩ := mem_biUnion.mp h
  · exact (z q).elim
  have e : i = j := mem_singleton.mp q
  exact e.symm ▸ w

end
end Erdos1189.Incidence
