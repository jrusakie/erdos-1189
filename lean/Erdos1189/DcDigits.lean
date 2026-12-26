import Erdos1189.DcOff

/-! A large leaf can be tight at at most one tuple of digits.
All inequalities are integral. -/
namespace Erdos1189.Dense.Dc.Data
open Finset
open scoped Classical
noncomputable section

variable (t : Data)

def debit (s : Wire) (i p : ℕ) (b : Word) : Ink :=
  ∑ j ∈ range t.J, atLetter (s.common i p j) (t.B i j) (b j)
def saved (s : Wire) (i p : ℕ) (b : Word) : Scope := spare p (t.debit s i p b)
def Roomy (s : Wire) (i p : ℕ) (b : Word) : Prop :=
  p ≤ 4 * t.J * (t.saved s i p b).card

variable {t} {i p j a : ℕ} {s : Wire} {b : Word}

theorem saved_each (ha : a ∈ t.saved s i p b) (hj : j < t.J) :
    a ∈ openAt (s.common i p j) (t.B i j) p (b j) := by
  obtain ⟨m,e⟩ := spare_mem.mp ha
  exact spare_mem.mpr ⟨m,fun y hy => e y (Multiset.mem_sum.mpr ⟨j,mem_range.mpr hj,hy⟩)⟩

theorem Sound.digit_sum (h : t.Sound) (p : ℕ) :
    ∑ j ∈ range t.J, t.digitQuota p j = p - t.Dp p := by
  have eq : ((range t.J).filter fun j => j < (p - t.Dp p) % t.J) = range ((p - t.Dp p) % t.J) := by
    ext j
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun a => ⟨a.trans (Nat.mod_lt _ h.J_pos),a⟩⟩
  unfold digitQuota
  rw [sum_add_distrib,← sum_filter,eq]
  simp only [sum_const,card_range,smul_eq_mul,mul_one]
  rw [add_comm]
  exact Nat.mod_add_div _ _

theorem Sound.allow_lt (h : t.Sound) (hi : i ∈ t.large t.bands) (hp : p ∈ t.F i) :
    t.Dp p < p := by
  have := ((h.large_size i hi).2.2.2 p hp).1
  have := Nat.le_mul_of_pos_left (t.Dp p) (show 0 < 8 * t.J by have := h.J_pos; omega)
  omega

theorem Sound.digit_half (h : t.Sound) (hi : i ∈ t.large t.bands) (hp : p ∈ t.F i)
    (j : ℕ) : p < 2 * t.J * t.digitQuota p j := by
  obtain ⟨a,b⟩ := (h.large_size i hi).2.2.2 p hp
  have c := Nat.mul_le_mul_right (t.Dp p) (show 8 ≤ 8*t.J by have := h.J_pos; omega)
  have := Nat.mod_add_div (p-t.Dp p) t.J
  have := Nat.mod_lt (p-t.Dp p) h.J_pos
  have low : (p-t.Dp p) / t.J ≤ t.digitQuota p j := Nat.le_add_right _ _
  rw [Nat.mul_assoc]
  have := Nat.mul_le_mul_left t.J low
  omega

theorem WirePaid.debit_each (pay : t.WirePaid s) (hi : i ∈ t.large t.bands)
    (hp : p ∈ t.F i) (b : Word) (hj : j < t.J) :
    (atLetter (s.common i p j) (t.B i j) (b j)).card ≤ t.digitQuota p j :=
  (atLetter_card _ _ _).trans (pay.common i hi p hp j hj)

theorem Sound.saved_min (h : t.Sound) (pay : t.WirePaid s) (hi : i ∈ t.large t.bands)
    (hp : p ∈ t.F i) (b : Word) : t.Dp p ≤ (t.saved s i p b).card := by
  have cap : (t.debit s i p b).card ≤ p - t.Dp p := by
    rw [debit,Multiset.card_sum,←h.digit_sum p]
    exact sum_le_sum fun _ hj => pay.debit_each hi hp b (mem_range.mp hj)
  have := spare_card p (t.debit s i p b)
  have := h.allow_lt hi hp
  unfold saved
  omega

theorem Sound.debit_loss (h : t.Sound) (pay : t.WirePaid s) (hi : i ∈ t.large t.bands)
    (hp : p ∈ t.F i) (b : Word) (hj : j < t.J) :
    t.Dp p + t.digitQuota p j ≤ (t.saved s i p b).card +
      (atLetter (s.common i p j) (t.B i j) (b j)).card := by
  let f (k : ℕ) := (atLetter (s.common i p k) (t.B i k) (b k)).card
  have u : (t.debit s i p b).card =
      (∑ k ∈ (range t.J).erase j, f k) + f j := by
    rw [debit,Multiset.card_sum,sum_erase_add _ _ (mem_range.mpr hj)]
  have l : p - t.Dp p = (∑ k ∈ (range t.J).erase j, t.digitQuota p k) + t.digitQuota p j := by
    rw [sum_erase_add _ _ (mem_range.mpr hj),h.digit_sum]
  have a : (∑ k ∈ (range t.J).erase j, f k) ≤ ∑ k ∈ (range t.J).erase j, t.digitQuota p k :=
    sum_le_sum fun _ hk => pay.debit_each hi hp b (mem_range.mp (mem_of_mem_erase hk))
  have sp : p ≤ (t.saved s i p b).card + (t.debit s i p b).card := spare_card _ _
  have := h.allow_lt hi hp
  change _ ≤ _ + f j
  omega

theorem Sound.digits_full (h : t.Sound) (pay : t.WirePaid s) (hi : i ∈ t.large t.bands)
    (hp : p ∈ t.F i) (eq : (t.saved s i p b).card = t.Dp p) (hj : j < t.J) :
    (s.common i p j).card = t.digitQuota p j := by
  have := h.debit_loss pay hi hp b hj
  have := atLetter_card (s.common i p j) (t.B i j) (b j)
  have := pay.common _ hi _ hp _ hj
  omega

theorem Sound.saved_tight (h : t.Sound) (pay : t.WirePaid s)
    (hi : i ∈ t.large t.bands) (hp : p ∈ t.F i) (n : ¬t.Roomy s i p b) (hj : j < t.J) :
    t.digitQuota p j < 2 * (atLetter (s.common i p j) (t.B i j) (b j)).card := by
  by_contra! e
  have := h.debit_loss pay hi hp b hj
  have q : t.digitQuota p j ≤ 2 * (t.saved s i p b).card := by omega
  have a := Nat.mul_le_mul_left (2*t.J) q
  rw [←Nat.mul_assoc (2*t.J) 2,show 2*t.J*2 = 4*t.J by omega] at a
  exact n ((h.digit_half hi hp j).le.trans a)

theorem Sound.tight_single (h : t.Sound) (pay : t.WirePaid s)
    (hi : i ∈ t.large t.bands) (hp : p ∈ t.F i) (A : ℕ → Scope) :
    ((box (range t.J) A).filter (fun b => ¬t.Roomy s i p b)).card ≤ 1 := by
  apply card_le_one.mpr
  intro b hb c hc
  obtain ⟨mb,nb⟩ := mem_filter.mp hb
  obtain ⟨mc,nc⟩ := mem_filter.mp hc
  refine box_ext mb mc ?_
  intro j hj
  have a := h.saved_tight pay hi hp nb (mem_range.mp hj)
  have d := h.saved_tight pay hi hp nc (mem_range.mp hj)
  by_contra ne
  have := atLetter_exclusive (s.common i p j) (t.B i j) ne
  have := pay.common _ hi _ hp _ (mem_range.mp hj)
  omega

end
end Erdos1189.Dense.Dc.Data
