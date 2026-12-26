import Erdos1189.DcDigits

/-! Address selection for the shared bands. -/
namespace Erdos1189.Dense.Dc.Data
open Finset
open scoped Classical
noncomputable section

variable (t : Data)

def slots (s : Wire) (v : BandSet) (i z j : ℕ) : Scope :=
  openAt ((s.own v).digit i j) (t.G v) (t.B i j) z

def DigitPaidAt (s : Wire) (v : BandSet) (i z : ℕ) : Prop :=
  ∀ j < t.J, (atLetter ((s.own v).digit i j) (t.G v) z).card = t.B i j - t.m i

structure AimBig (s : Wire) (v : BandSet) (i p z : ℕ) (b : Word) : Prop where
  allowed : ∀ j < t.J, b j ∈ t.slots s v i z j
  room : ∀ q ∈ t.F i, q ≠ p → t.Roomy s i q b
  exact : (t.saved s i p b).card = t.Dp p → t.DigitPaidAt s v i z

variable {t} {i p j z : ℕ} {s : Wire} {b : Word} {v : BandSet}

theorem Sound.many_digits (h : t.Sound) (pay : t.WirePaid s)
    (hi : i ∈ t.large t.bands) (A : ℕ → Scope) (P : Scope) (sub : P ⊆ t.F i)
    (k : P.card < (box (range t.J) A).card) :
    ∃ b ∈ box (range t.J) A, ∀ p ∈ P, t.Roomy s i p b := by
  let T (p : ℕ) := (box (range t.J) A).filter fun b => ¬t.Roomy s i p b
  have cap : (P.biUnion T).card ≤ P.card := by
    refine card_biUnion_le.trans ?_
    have a : (∑ p ∈ P, (T p).card) ≤ ∑ _p ∈ P, 1 :=
      sum_le_sum fun p hp => h.tight_single pay hi (sub hp) A
    simpa using a
  obtain ⟨b,hb,hb'⟩ := outside (lt_of_le_of_lt cap k)
  exact ⟨b,hb,fun p hp => by_contra fun n => hb'
    (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hb,n⟩⟩)⟩

theorem Sound.free_band (h : t.Sound) (pay : t.WirePaid s)
    (hi : i ∈ t.large t.bands) :
    ∃ b : Word, (∀ j < t.J, b j < t.B i j) ∧ ∀ p ∈ t.F i, t.Roomy s i p b := by
  obtain ⟨cnt,mpos,wide,_⟩ := h.large_size _ hi
  let A (j : ℕ) := range (t.B i j)
  have hc : (t.F i).card < (box (range t.J) A).card := by
    rw [cnt,box_card]
    have lt : (∏ _j ∈ range t.J, t.m i) < ∏ j ∈ range t.J, (A j).card :=
      prod_lt_prod₀ (fun _ _ => mpos)
        (fun j hj => by simpa [A] using (wide j (mem_range.mp hj)).le)
        ⟨0,mem_range.mpr h.J_pos,by simpa [A] using wide 0 h.J_pos⟩
    simpa using lt
  obtain ⟨b,hb,r⟩ := h.many_digits pay hi A (t.F i) (Finset.Subset.refl _) hc
  exact ⟨b,fun j hj => mem_range.mp (box_on hb j (mem_range.mpr hj)),r⟩

theorem Sound.saved_strict (h : t.Sound) (hi : i ∈ t.large t.bands)
    (hp : p ∈ t.F i) (r : t.Roomy s i p b) : t.Dp p < (t.saved s i p b).card := by
  have e := ((h.large_size i hi).2.2.2 _ hp).1
  by_contra! n
  have bad := Nat.mul_le_mul_left (4*t.J) n
  have more := Nat.mul_le_mul_right (t.Dp p) (show 4*t.J ≤ 8*t.J by omega)
  exact (not_lt_of_ge (le_trans r (bad.trans more))) e

theorem Sound.aim_big (h : t.Sound) (pay : t.WirePaid s) (hv : v ∈ t.V)
    (hi : i ∈ t.large v) (hp : p ∈ t.F i) (z : ℕ) :
    ∃ b : Word, t.AimBig s v i p z b := by
  have hi' := large_band hv hi
  obtain ⟨cnt,mpos,wide,_⟩ := h.large_size i hi'
  let A := t.slots s v i z
  have ge (j : ℕ) (hj : j ∈ range t.J) : t.m i ≤ (A j).card :=
    openAt_lb ((pay.own _ hv).digit _ hi j (mem_range.mp hj))
      (wide j (mem_range.mp hj)).le _ _
  have ge' : (t.F i).card ≤ (box (range t.J) A).card := by
    rw [cnt,box_card]
    simpa using prod_le_prod₀ (fun _ _ => mpos.le) ge
  rcases ge'.eq_or_lt with eq|lt
  · have eq' : ∀ j ∈ range t.J, (A j).card = t.m i := by
      apply prod_rigid (fun _ _ => mpos) ge
      simpa [box_card,cnt] using eq.ge
    have cap : ((t.F i).erase p).card < (box (range t.J) A).card :=
      lt_of_lt_of_le (card_erase_lt_of_mem hp) ge'
    obtain ⟨b,hb,r⟩ := h.many_digits pay hi' A _ (erase_subset _ _) cap
    refine ⟨b,fun j hj => box_on hb _ (mem_range.mpr hj),
      fun q hq hne => r _ (mem_erase.mpr ⟨hne,hq⟩),?_⟩
    intro _ j hj
    exact (openAt_eq ((pay.own _ hv).digit _ hi j hj) (wide j hj).le
      (eq' j (mem_range.mpr hj))).2
  obtain ⟨b,hb,r⟩ := h.many_digits pay hi' A _ (Finset.Subset.refl _) lt
  exact ⟨b,fun j hj => box_on hb _ (mem_range.mpr hj),fun q hq _ => r q hq,
    fun eq => False.elim ((h.saved_strict hi' hp (r p hp)).ne' eq)⟩

end
end Erdos1189.Dense.Dc.Data
