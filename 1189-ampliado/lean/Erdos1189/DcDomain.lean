import Erdos1189.DcSmall

/-! Remaining letters on a large leaf after the shared digits and the
private allowance reduction. -/
namespace Erdos1189.Dense.Dc.Data
open Finset
open scoped Classical
noncomputable section

variable (t : Data)

def charge (s : Wire) (v : BandSet) (c : Word) (p : ℕ) : Ink :=
  if p ∈ t.reduced v then atLetter ((s.own v).trim p) (t.C v p) (c (t.C v p)) else 0
def bigDomain (s : Wire) (v : BandSet) (c : Word) (i : ℕ) (b : Word) (p : ℕ) : Scope :=
  t.saved s i p b \ projected (t.charge s v c p) p

def domain (s : Wire) (v : BandSet) (c : Word) (a : ℕ → Arm) (b : Digits) (p : ℕ) : Scope :=
  let i := t.which p
  if i ∈ t.large t.bands then t.bigDomain s v c i (b i) p
  else if i ∈ t.small v then t.smDomain v ((s.own v).small i) (a i) p
  else range p

variable {t} {i j p u : ℕ} {s : Wire} {v : BandSet} {c x : Word} {b : Digits} {a : ℕ → Arm}

theorem bigDomain_lt (m : u ∈ t.bigDomain s v c i x p) : u < p :=
  (spare_mem.mp (mem_sdiff.mp m).1).1

theorem bigDomain_safe (m : u ∈ t.bigDomain s v c i x p) (hp : p ∈ t.reduced v) :
    u ∈ openAt ((s.own v).trim p) (t.C v p) p (c (t.C v p)) := by
  have n := (mem_sdiff.mp m).2
  rw [charge,ite_eq_left hp] at n
  exact mem_sdiff.mpr ⟨mem_range.mpr (bigDomain_lt m),n⟩

theorem domain_lt (m : u ∈ t.domain s v c a b p) : u < p := by
  simp only [domain] at m
  split at m
  · exact bigDomain_lt m
  split at m
  · exact openAt_lt m
  exact mem_range.mp m

theorem Sound.domain_big (h : t.Sound) (hi : i ∈ t.large t.bands) (hp : p ∈ t.F i) :
    t.domain s v c a b p = t.bigDomain s v c i (b i) p := by
  simp [domain,h.which_eq (large_mem.mp hi).1 hp,hi]

theorem Sound.domain_small (h : t.Sound) (hv : v ∈ t.V) (hi : i ∈ t.small v) (hp : p ∈ t.F i) :
    t.domain s v c a b p = t.smDomain v ((s.own v).small i) (a i) p := by
  have no : i ∉ t.large t.bands := fun e => not_lt_of_ge (small_mem.mp hi).2 (large_mem.mp e).2
  simp [domain,h.which_eq (band_mem hv (small_mem.mp hi).1) hp,hi,no]

theorem bigDomain_loss (t : Data) (s : Wire) (v : BandSet) (c : Word) (i : ℕ) (x : Word) (p : ℕ) :
    (t.saved s i p x).card ≤ (t.bigDomain s v c i x p).card + (t.charge s v c p).card := by
  refine le_trans (card_le_card_sdiff_add_card (t:=projected (t.charge s v c p) p)) ?_
  exact Nat.add_le_add_left (projected_card _ _) _

theorem Sound.charge_bound (h : t.Sound) (pay : t.WirePaid s) (hv : v ∈ t.V)
    (hi : i ∈ t.large t.bands) (hp : p ∈ t.F i) (c : Word) :
    (t.charge s v c p).card ≤ t.Dp p - t.d v p := by
  rw [charge]
  split
  · rename_i m
    have e := (pay.own _ hv).trim _ m
    rw [reduction,ite_eq_right (h.ext_leaf hv hi hp)] at e
    exact (atLetter_card _ _ _).trans e
  simp

theorem Sound.big_low (h : t.Sound) (pay : t.WirePaid s) (hv : v ∈ t.V)
    (hi : i ∈ t.large v) (hp : p ∈ t.F i) (c x : Word) :
    t.d v p ≤ (t.bigDomain s v c i x p).card := by
  have k := large_band hv hi
  have := h.charge_bound pay hv k hp c
  have := h.saved_min pay k hp x
  have := h.allowance _ hv _ hi _ hp
  have := bigDomain_loss t s v c i x p
  omega

theorem Sound.big_wide (h : t.Sound) (pay : t.WirePaid s) (hv : v ∈ t.V)
    (hi : i ∈ t.large t.bands) (hp : p ∈ t.F i) (c : Word) (room : t.Roomy s i p x) :
    p ≤ 8*t.J*(t.bigDomain s v c i x p).card := by
  have a : (t.charge s v c p).card ≤ t.Dp p := (h.charge_bound pay hv hi hp c).trans (Nat.sub_le _ _)
  have := Nat.mul_le_mul_left (8*t.J) a
  have := Nat.mul_le_mul_left (8*t.J) (bigDomain_loss t s v c i x p)
  rw [Nat.mul_add] at this
  have := ((h.large_size i hi).2.2.2 p hp).1
  unfold Roomy at room
  rw [Nat.mul_assoc] at room
  simp only [Nat.mul_assoc] at *
  omega

theorem Sound.big_rigid (h : t.Sound) (pay : t.WirePaid s) (hv : v ∈ t.V)
    (hi : i ∈ t.large v) (hp : p ∈ t.F i)
    (eq : (t.bigDomain s v c i x p).card = t.d v p) :
    (t.saved s i p x).card = t.Dp p ∧ (t.charge s v c p).card = t.Dp p - t.d v p := by
  have k := large_band hv hi
  have := h.charge_bound pay hv k hp c
  have := h.saved_min pay k hp x
  have := h.allowance _ hv _ hi _ hp
  have := bigDomain_loss t s v c i x p
  omega

end
end Erdos1189.Dense.Dc.Data
