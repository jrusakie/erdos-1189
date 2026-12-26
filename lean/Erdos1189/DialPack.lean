import Erdos1189.ShadowBudget
import Erdos1189.Packing
namespace Erdos1189.Barrier.Dial
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
open Erdos1189.Box Erdos1189.Low
noncomputable section
open scoped Classical
variable {K R : Type} [Field K] [Field R] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {P : Collection}

/-! One prime with p tags on one coordinate. -/

def line (p : ℕ) : Plan Unit Unit where
  size _ := p
  scope _ := {()}
  quota _ := p

theorem critical (p : ℕ) : Critical (line p) := by
  constructor
  · refine ⟨fun _ => mono () (range p),fun r => (mono_le _ _).trans (card_range _).le,?_⟩
    exact fun _ v => ⟨(),mono_hit (mem_range.mpr (v ()))⟩
  intro M w c r
  apply le_antisymm (w r)
  have f : range p ⊆ (M r).image (fun a => a ()) := by
    intro i hi
    obtain ⟨⟨⟩,h⟩ := c (fun _ => i) (fun _ => mem_range.mp hi)
    exact one.mp h
  exact (card_range p).ge.trans ((card_le_card f).trans card_image_le)

def extra (p : ℕ) := 2*(p-2)

theorem extra_big (b : 7 ≤ p) : p < extra p := by unfold extra; omega

theorem extra_dvd (q : p.Prime) (b : 7 ≤ p) : extra p ∣ clock (p-1) := by
  have c : Nat.Coprime 2 (p-2) := by
    obtain ⟨l,h⟩ := q.odd_of_ne_two (by omega)
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  exact c.mul_dvd_of_dvd_of_dvd (ticks (by decide) (by omega)) (ticks (by omega) (by omega))

def pack (q : p.Prime) (b : 7 ≤ p) : Packing (line p) (p-1) where
  shape := ⟨fun _ => singleton_nonempty _,fun _ _ _ => Subsingleton.elim _ _⟩
  primes := ⟨fun _ => q,fun _ => show p-1 < p by omega,fun _ _ _ => Subsingleton.elim _ _⟩
  tags _ := insert (extra p) (Icc 1 (p-1))
  counts _ := by
    rw [card_insert_of_notMem, Nat.card_Icc]
    · change p-1+1-1+1 = p
      omega
    · have h := extra_big b
      simp only [mem_Icc]
      omega
  low _ _ ht := by
    rcases mem_insert.mp ht with e|m
    · rw [e]; exact extra_dvd q b
    exact ticks (mem_Icc.mp m).1 (mem_Icc.mp m).2
  reader _ ht := ⟨(),mem_insert_of_mem ht⟩

theorem code_eq (p : ℕ) (u : Unit) (t : ℕ) : code (line p) u t = t * p := by
  simp [code,line,Box.volume]

theorem limit (q : p.Prime) (b : 7 ≤ p) :
    ∀ i ∈ (pack q b).family, i ≤ 2*p*p := by
  apply (pack q b).limit (Nat.mul_le_mul (by omega) (by omega))
  intro u t h
  rw [code_eq]
  apply Nat.mul_le_mul_right
  change t ∈ insert (extra p) (Icc 1 (p-1)) at h
  simp only [mem_insert, mem_Icc, extra] at h
  omega

end
end Erdos1189.Barrier.Dial
