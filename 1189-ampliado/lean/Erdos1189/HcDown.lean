import Erdos1189.HaData

/-! Count incidences between consecutive stable levels. The map
remembers the deleted label, so no choice of a core is needed to
reconstruct an incidence. -/
namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

variable {U D : Mask} {k j : ℕ}

namespace Hc

def cuts (D : Mask) := D.filter fun d => D.erase d = Profile.peel (D.erase d)

theorem enough (r : Room U k) (t : k ≤ j) (h : D ∈ level U (j+1)) :
    k ≤ 2 * (cuts D).card := by
  obtain ⟨sub,eq,valid⟩ := mem_level.mp h
  obtain ⟨A,s,small,keep⟩ := r D sub valid
  have good : D \ A ⊆ cuts D := by
    intro d hd
    obtain ⟨m,o⟩ := mem_sdiff.mp hd
    refine mem_filter.mpr ⟨m,keep _ ?_ (erase_subset _ _)⟩
    intro i hi
    exact mem_erase.mpr ⟨fun e => o (e ▸ hi),s hi⟩
  have z := card_le_card good
  rw [card_sdiff_of_subset s] at z
  omega

def lower (p : Σ _ : Mask, ℕ) : Σ _ : Mask, ℕ := ⟨p.1.erase p.2,p.2⟩
def lift (p : Σ _ : Mask, ℕ) : Σ _ : Mask, ℕ := ⟨insert p.2 p.1,p.2⟩

theorem recover (p : Σ _ : Mask, ℕ) (h : p ∈ (level U (j+1)).sigma cuts) :
    lift (lower p) = p := by
  obtain ⟨D,d⟩ := p
  have m : d ∈ D := (mem_filter.mp (mem_sigma.mp h).2).1
  simp only [lower,lift,insert_erase m]

theorem incidence (U : Mask) (j : ℕ) :
    (∑ D ∈ level U (j+1), (cuts D).card) ≤ ∑ B ∈ level U j, (U \ B).card := by
  rw [← card_sigma,← card_sigma]
  apply card_le_card_of_injOn lower
  · rintro ⟨D,d⟩ h
    obtain ⟨g,t⟩ := mem_sigma.mp h
    obtain ⟨s,c,_⟩ := mem_level.mp g
    obtain ⟨m,e⟩ := mem_filter.mp t
    refine mem_sigma.mpr ⟨mem_level.mpr ⟨(erase_subset d D).trans s,?_,e⟩,
      mem_sdiff.mpr ⟨s m,notMem_erase _ _⟩⟩
    change (D.erase d).card = j
    rw [card_erase_of_mem m,c,Nat.add_sub_cancel]
  intro a ha b hb eq
  exact (recover a ha).symm.trans ((congrArg lift eq).trans (recover b hb))

end Hc

theorem down (r : Room U k) (t : k ≤ j) :
    k * (level U (j+1)).card ≤ 2 * (U.card - k) * (level U j).card := by
  have le (B : Mask) (h : B ∈ level U j) : (U \ B).card ≤ U.card - k := by
    obtain ⟨sub,eq,_⟩ := mem_level.mp h
    rw [card_sdiff_of_subset sub,eq]
    exact Nat.sub_le_sub_left t _
  calc
    _ = ∑ _D ∈ level U (j+1), k := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ D ∈ level U (j+1), 2 * (Hc.cuts D).card := sum_le_sum fun _ => Hc.enough r t
    _ = 2 * ∑ D ∈ level U (j+1), (Hc.cuts D).card := (mul_sum ..).symm
    _ ≤ 2 * ∑ _B ∈ level U j, (U.card-k) :=
      Nat.mul_le_mul_left _ ((Hc.incidence _ _).trans (sum_le_sum le))
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm (level U j).card,mul_assoc]

end Erdos1189.Sieved
