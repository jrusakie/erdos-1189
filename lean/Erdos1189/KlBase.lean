import Erdos1189.KlReady
import Mathlib.Data.Nat.Prime.Pow

/-! A quantitative version of the slot argument of DlBase. The tags
now depend on the prime so that the marker set can grow with n. -/
namespace Erdos1189.Dense.Kl
open Finset Filter Low
open scoped Classical
noncomputable section

variable {M T : Scope} {n i p q j k r m : ℕ}

def label (n : ℕ) (M : Scope) (p j i : ℕ) := p^(j+1) * tag n M p i

def base (n : ℕ) (M : Scope) :=
  (((Icc 1 n) ×ˢ (range n)).image fun x => x.1 * tag n M x.1.minFac x.2).filter
    fun m => ∃ p j i, Dl.Row n M p j i ∧ label n M p j i = m

theorem mem_base : m ∈ base n M ↔ ∃ p j i, Dl.Row n M p j i ∧ label n M p j i = m := by
  refine ⟨fun h => (mem_filter.mp h).2,fun e => mem_filter.mpr ⟨?_,e⟩⟩
  obtain ⟨p,j,i,h,rfl⟩ := e
  refine mem_image.mpr ⟨⟨p^(j+1),i⟩,mem_product.mpr ⟨mem_Icc.mpr
    ⟨pow_pos h.prime.pos _,h.small⟩,mem_range.mpr
    (Nat.lt_of_succ_lt (h.index.trans_le h.prime_le))⟩,?_⟩
  simp only [h.prime.pow_minFac (Nat.succ_ne_zero j),label]

theorem card_le (n : ℕ) (M : Scope) : (base n M).card ≤ n^2 := by
  unfold base
  apply (card_filter_le _ _).trans
  apply card_image_le.trans
  rw [card_product,card_range,Nat.card_Icc,pow_two]
  simp

theorem Ready.info (s : Ready n M) (h : Dl.Row n M p j i) :
    (0 < tag n M p i ∧ tag n M p i ≤ n^2) ∧ tag n M p i ∣ lowN n M ∧
    ∀ q : ℕ, Nat.Prime q → q ∣ tag n M p i → q < p :=
  mem_options.mp (s.tagged h.prime_le h.index)

theorem Ready.coprime (s : Ready n M) (h : Dl.Row n M p j i) :
    p.Coprime (tag n M p i) :=
  h.prime.coprime_iff_not_dvd.mpr fun d => lt_irrefl p ((s.info h).2.2 _ h.prime d)

theorem Ready.largest (s : Ready n M) (h : Dl.Row n M p j i) (hq : q.Prime)
    (hd : q ∣ label n M p j i) : q ≤ p := by
  rcases hq.dvd_mul.mp hd with d|d
  · exact Nat.le_of_dvd h.prime.pos (hq.dvd_of_dvd_pow d)
  exact ((s.info h).2.2 q hq d).le

theorem Ready.height (s : Ready n M) (h : Dl.Row n M p j i) :
    (label n M p j i).factorization p = j+1 := by
  rw [label,Nat.factorization_mul (pow_ne_zero _ h.prime.ne_zero) (s.info h).1.1.ne',
    Finsupp.add_apply,Nat.factorization_pow_self h.prime,Nat.factorization_eq_zero_of_not_dvd
      (h.prime.coprime_iff_not_dvd.mp (s.coprime h)),add_zero]

theorem prime_dvd (_h : Dl.Row n M p j i) : p ∣ label n M p j i :=
  (dvd_pow_self _ (Nat.succ_ne_zero j)).trans (dvd_mul_right _ _)

theorem Ready.unique (s : Ready n M) (h : Dl.Row n M p j i) (h' : Dl.Row n M q k r)
    (e : label n M p j i = label n M q k r) : p = q ∧ j = k ∧ i = r := by
  have eq := le_antisymm (s.largest h' h.prime (e ▸ prime_dvd h))
    (s.largest h h'.prime (e.symm ▸ prime_dvd h'))
  subst q
  have ej : j+1 = k+1 := by rw [← s.height h,← s.height h',e]
  have ej' : j = k := by omega
  subst k
  exact ⟨rfl,rfl,s.distinct h.prime_le h.index h'.index
    (Nat.eq_of_mul_eq_mul_left (pow_pos h.prime.pos _) e)⟩

theorem Ready.read (s : Ready n M) (h : m ∈ base n M) : m ∣ lowN n M := by
  obtain ⟨p,j,i,hr,rfl⟩ := mem_base.mp h
  exact ((s.coprime hr).pow_left _).mul_dvd_of_dvd_of_dvd
    ((pow_dvd_lowN_iff hr.prime (Nat.succ_pos j)).mpr ⟨hr.small,hr.free⟩)
    (s.info hr).2.1

theorem Ready.legal (s : Ready n M) (h : m ∈ base n M) : 1 < m ∧ m ≤ n^3 := by
  obtain ⟨p,j,i,hr,rfl⟩ := mem_base.mp h
  have low := Nat.le_self_pow (Nat.succ_ne_zero j) p
  refine ⟨hr.prime.one_lt.trans_le (low.trans (Nat.le_mul_of_pos_right _ (s.info hr).1.1)),?_⟩
  rw [pow_succ' n]
  exact Nat.mul_le_mul hr.small (s.info hr).1.2

def seat (n : ℕ) (M : Scope) {N : ℕ} (z : Slot (Alphabet (L:=N))) :=
  label n M z.fst.fst.val z.fst.snd.val z.snd.val

theorem fit {T : Scope} {N : ℕ} (incl : T ⊆ base n M) (nz : N ≠ 0)
    (div : ∀ m ∈ T, m ∣ N) : T.card ≤ cost N := by
  have incl' : T ⊆ univ.image (seat n M (N:=N)) := by
    intro m hm
    obtain ⟨p,j,i,h,rfl⟩ := mem_base.mp (incl hm)
    have hpn := (prime_dvd h).trans (div _ hm)
    have hj : j+1 ≤ N.factorization p := (h.prime.pow_dvd_iff_le_factorization nz).mp
      ((dvd_mul_right _ _).trans (div _ hm))
    let w : Place N := ⟨⟨p,Nat.mem_primeFactors.mpr ⟨h.prime,hpn,nz⟩⟩,⟨j,hj⟩⟩
    have hlim : i < Fintype.card (Alphabet w) - 1 := by
      rw [show Fintype.card (Alphabet w) = p from Fintype.card_fin _]
      have := h.index
      omega
    exact mem_image.mpr ⟨⟨w,⟨i,hlim⟩⟩,mem_univ _,rfl⟩
  refine (card_le_card incl').trans (card_image_le.trans ?_)
  rw [cost_eq_slots]
  simp only [Slot,card_univ,Fintype.card_sigma,Fintype.card_fin,le_refl]

theorem fails {T : Scope} (incl : T ⊆ base n M) : ¬ IsCoveringSet T := by
  intro h
  obtain ⟨S,si,hs⟩ := reduce_to_irreducible h
  exact (simpson hs).not_ge (fit (si.trans incl) (period_ne hs.1.1) fun _ hm => divides_period hm)

end
end Erdos1189.Dense.Kl
