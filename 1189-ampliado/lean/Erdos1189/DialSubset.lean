import Erdos1189.DialPack
namespace Erdos1189.Barrier.Dial
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
open Erdos1189.Box Erdos1189.Low
noncomputable section
open scoped Classical
variable {K R : Type} [Field K] [Field R] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {P : Collection}

/-! Remove one redundant tag for reading the low clock. This is a
proper subset of an irreducible family, with a prescribed period. -/

def hand (p : ℕ) := base (p-1) ∪ (Icc 1 (p-1)).image (fun j => j*p)

theorem low (h : i ∈ base (p-1)) : i ∈ hand p := mem_union_left _ h
theorem high (h : j ∈ Icc 1 (p-1)) : j*p ∈ hand p := mem_union_right _ (mem_image_of_mem _ h)

theorem outside (q : p.Prime) (b : 7 ≤ p) : ¬ p ∣ clock (p-1) :=
  (pack q b).primes.low ()

theorem full (q : p.Prime) (b : 7 ≤ p) :
    period (hand p) = clock (p-1)*p := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact dvd_mul_of_dvd_left (reads h) _
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mul_dvd_mul (ticks (mem_Icc.mp hj).1 (mem_Icc.mp hj).2) dvd_rfl
  apply (q.coprime_iff_not_dvd.mpr (outside q b)).symm.mul_dvd_of_dvd_of_dvd
  · apply Finset.lcm_dvd
    exact fun j h => (dvd_mul_right j p).trans (divides_period (high h))
  exact (dvd_mul_left p 1).trans (divides_period (high (mem_Icc.mpr ⟨le_rfl,by omega⟩)))

theorem proper_subset (q : p.Prime) (b : 7 ≤ p) :
    hand p ⊂ (pack q b).family := by
  have g : ∀ t ∈ insert (extra p) (Icc 1 (p-1)), t*p ∈ (pack q b).family := by
    intro t h
    rw [←code_eq p ()]
    exact mem_union_right _ ((pack q b).mem_high ⟨(),t,h⟩)
  constructor
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact mem_union_left _ h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact g _ (mem_insert_of_mem hj)
  intro h
  rcases mem_union.mp (h (g _ (mem_insert_self _ _))) with a|a
  · exact outside q b ((dvd_mul_left p _).trans (reads a))
  obtain ⟨j,hj,e⟩ := mem_image.mp a
  have u := Nat.eq_of_mul_eq_mul_right q.pos e
  have v := extra_big b
  have w := (mem_Icc.mp hj).2
  omega

theorem irreducible (q : p.Prime) (b : 7 ≤ p) :
    IsIrreducibleCoveringSet (pack q b).family :=
  (pack q b).irreducible (critical p) (by omega)

theorem small (q : p.Prime) (b : 7 ≤ p) : (pack q b).family.card ≤ 2*p*p := by
  have s : (pack q b).family ⊆ Icc 1 (2*p*p) := fun i m =>
    mem_Icc.mpr ⟨((pack q b).legal i m).le,limit q b i m⟩
  simpa [Nat.card_Icc] using card_le_card s

end
end Erdos1189.Barrier.Dial
