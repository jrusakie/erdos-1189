import Erdos1189.Maximum

/-! A small-prime period with one prescribed hole and no way
to make only one hole after losing a row. -/
namespace Erdos1189.Low
open Finset
open scoped Classical
noncomputable section

def clock (L : ℕ) := (Icc 1 L).lcm id

theorem clock_ne (L : ℕ) : clock L ≠ 0 :=
  lcm_ne_zero_iff.mpr fun _ h => ne_of_gt (mem_Icc.mp h).1

theorem ticks {L m : ℕ} (hm : 0 < m) (h : m ≤ L) : m ∣ clock L :=
  dvd_lcm (mem_Icc.mpr ⟨hm,h⟩)

theorem big {L : ℕ} (h : 2 ≤ L) : 1 < clock L :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (clock_ne _)) (ticks (by decide : 0 < 2) h)

def Being (L m p : ℕ) := p.Prime ∧ ∃ j i : ℕ,
  p ^ (j+1) ≤ L ∧ 0 < i ∧ i < p ∧ m = p ^ (j+1) * i

def base (L : ℕ) := (Icc 2 (L*L)).filter fun m => ∃ p, Being L m p

variable {L m p q j i : ℕ}

theorem mem_base : m ∈ base L ↔ ∃ p, Being L m p := by
  refine ⟨fun h => (mem_filter.mp h).2,fun e => mem_filter.mpr ⟨?_,e⟩⟩
  obtain ⟨p,hp,j,i,cut,hi,hlt,rfl⟩ := e
  have le : p ≤ p^(j+1) := Nat.le_self_pow (by omega) _
  exact mem_Icc.mpr ⟨hp.two_le.trans (le.trans (Nat.le_mul_of_pos_right _ hi)),
    Nat.mul_le_mul cut (hlt.le.trans (le.trans cut))⟩

theorem bounds (h : m ∈ base L) : 1 < m ∧ m ≤ L*L := mem_Icc.mp (mem_filter.mp h).1

theorem coprime (hp : p.Prime) (hi : 0 < i) (hi' : i < p) : p.Coprime i :=
  hp.coprime_iff_not_dvd.mpr fun h => hi'.not_ge (Nat.le_of_dvd hi h)

theorem reads (h : m ∈ base L) : m ∣ clock L := by
  obtain ⟨p,hp,j,i,cut,hi,hlt,rfl⟩ := mem_base.mp h
  have le : p ≤ p^(j+1) := Nat.le_self_pow (by omega) _
  exact ((coprime hp hi hlt).pow_left _).mul_dvd_of_dvd_of_dvd
    (ticks (pow_pos hp.pos _) cut) (ticks hi (hlt.le.trans (le.trans cut)))

theorem first (h : Being L m p) : p ∣ m := by
  obtain ⟨hp,j,i,_,_,_,rfl⟩ := h
  exact (dvd_pow_self _ (by omega : j+1 ≠ 0)).trans (dvd_mul_right _ _)

theorem largest (h : Being L m p) (hq : q.Prime) (hd : q ∣ m) : q ≤ p := by
  obtain ⟨hp,j,i,_,hi,hlt,rfl⟩ := h
  rcases hq.dvd_mul.mp hd with h|h
  · exact Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow h)
  · exact (Nat.le_of_dvd hi h).trans hlt.le

theorem clock_outside (h : 5 ≤ L) : clock L ∉ base L := by
  intro inside
  obtain ⟨p,hp⟩ := mem_base.mp inside
  have large := largest hp (by decide : Nat.Prime 5) (ticks (by decide) h)
  obtain ⟨hp,j,i,lt,hi,hip,he⟩ := hp
  have le : p ≤ L := (Nat.le_self_pow (by omega : j+1 ≠ 0) p).trans lt
  have fit (a : ℕ) (ha : 0 < a) (hap : a < p) : a ∣ i := by
    have d := ticks ha (hap.le.trans le)
    rw [he] at d
    exact ((coprime hp ha hap).pow_left _).symm.dvd_of_dvd_mul_left d
  have di := fit (p-1) (by omega) (by omega)
  have heq : i = p-1 := by have := Nat.le_of_dvd hi di; omega
  have dj := fit (p-2) (by omega) (by omega)
  have hu : p-2 ∣ 1 := by
    simpa [show i - (p-2) = 1 by omega] using Nat.dvd_sub dj (dvd_refl (p-2))
  have := Nat.le_of_dvd (by decide : 0 < 1) hu
  omega

def slotMod {N : ℕ} (z : Slot (Alphabet (L:=N))) :=
  z.fst.fst.val ^ (z.fst.snd.val + 1) * (z.snd.val + 1)

/-- This uses the slots of the smaller set's own period. -/
theorem fit {T : Finset ℕ} {N : ℕ} (incl : T ⊆ base L) (nz : N ≠ 0)
    (div : ∀ m ∈ T, m ∣ N) : T.card ≤ cost N := by
  have incl' : T ⊆ univ.image (slotMod (N:=N)) := by
    intro m hm
    obtain ⟨p,hp⟩ := mem_base.mp (incl hm)
    have hpn := (first hp).trans (div m hm)
    have hdiv := div m hm
    obtain ⟨hp,j,i,_,hi,hlt,rfl⟩ := hp
    have hj : j+1 ≤ N.factorization p := (hp.pow_dvd_iff_le_factorization nz).mp
      ((dvd_mul_right _ _).trans hdiv)
    let w : Place N := ⟨⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpn,nz⟩⟩,⟨j,hj⟩⟩
    have hlim : i-1 < Fintype.card (Alphabet w) - 1 := by
      rw [show Fintype.card (Alphabet w) = p from Fintype.card_fin _]
      omega
    refine mem_image.mpr ⟨⟨w,⟨i-1,hlim⟩⟩,mem_univ _,?_⟩
    change p ^ (j+1) * (i-1+1) = _
    rw [Nat.sub_add_cancel hi]
  refine (card_le_card incl').trans (card_image_le.trans ?_)
  rw [cost_eq_slots]
  simp only [Slot,card_univ,Fintype.card_sigma,Fintype.card_fin,le_refl]

theorem fails {T : Finset ℕ} (incl : T ⊆ base L) : ¬ IsCoveringSet T := by
  intro h
  obtain ⟨S,si,hs⟩ := reduce_to_irreducible h
  exact (simpson hs).not_ge (fit (si.trans incl) (period_ne hs.1.1) fun _ hm => divides_period hm)

end
end Erdos1189.Low
