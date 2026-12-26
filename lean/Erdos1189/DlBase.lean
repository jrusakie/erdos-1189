import Erdos1189.DlFactors

namespace Erdos1189.Dense.Dl
open Finset
open scoped Classical
noncomputable section

structure Row (n : ℕ) (M : Scope) (p j i : ℕ) : Prop where
  prime : p.Prime
  free : p ∉ M
  small : p^(j+1) ≤ n
  index : i+1 < p

def label (M : Scope) (p j i : ℕ) := p^(j+1) * tag M i

def base (n : ℕ) (M : Scope) :=
  (((Icc 1 n) ×ˢ (range n)).image fun x => x.1 * tag M x.2).filter
    fun m => ∃ p j i, Row n M p j i ∧ label M p j i = m

variable {M : Scope} {n i p q j k r m : ℕ}

theorem Row.prime_le (h : Row n M p j i) : p ≤ n :=
  (Nat.le_self_pow (by omega : j+1 ≠ 0) _).trans h.small

theorem Row.lower (h : Row n M p j i) : 1 < label M p j i :=
  h.prime.two_le.trans ((Nat.le_self_pow (by omega : j+1 ≠ 0) _).trans
    (Nat.le_mul_of_pos_right _ (tag_pos M i)))

theorem Row.prime_dvd (_h : Row n M p j i) : p ∣ label M p j i :=
  (dvd_pow_self _ (by omega : j+1 ≠ 0)).trans (dvd_mul_right _ _)

theorem Row.largest (h : Row n M p j i) (hq : q.Prime) (hd : q ∣ label M p j i) : q ≤ p := by
  rcases hq.dvd_mul.mp hd with d|d
  · exact Nat.le_of_dvd h.prime.pos (hq.dvd_of_dvd_pow d)
  exact (tag_small h.index hq d).le

theorem Row.height (h : Row n M p j i) : (label M p j i).factorization p = j+1 := by
  rw [label,Nat.factorization_mul (pow_ne_zero _ h.prime.ne_zero) (tag_pos _ _).ne',
    Finsupp.add_apply,Nat.factorization_pow_self h.prime,Nat.factorization_eq_zero_of_not_dvd
      (h.prime.coprime_iff_not_dvd.mp (tag_coprime h.prime h.index)),add_zero]

theorem Row.unique (h : Row n M p j i) (h' : Row n M q k r)
    (e : label M p j i = label M q k r) : p = q ∧ j = k ∧ i = r := by
  have eq := le_antisymm (h'.largest h.prime (e ▸ h.prime_dvd))
    (h.largest h'.prime (e.symm ▸ h'.prime_dvd))
  subst q
  have ej : j+1 = k+1 := by rw [← h.height,← h'.height,e]
  have ej' : j = k := by omega
  subst k
  exact ⟨rfl,rfl,tag_injective M (Nat.eq_of_mul_eq_mul_left (pow_pos h.prime.pos _) e)⟩

theorem Row.dvd (h : Row n M p j i) (hm : ∀ p ∈ M, Nat.Prime p) (h2 : 2 ∉ M)
    (hn : 2^stride M ≤ n) : label M p j i ∣ lowN n M :=
  ((tag_coprime h.prime h.index).pow_left _).mul_dvd_of_dvd_of_dvd
    ((pow_dvd_lowN_iff h.prime (Nat.succ_pos j)).mpr ⟨h.small,h.free⟩)
    (tag_dvd hm h2 hn (h.index.le.trans h.prime_le))

theorem mem_base : m ∈ base n M ↔ ∃ p j i, Row n M p j i ∧ label M p j i = m := by
  refine ⟨fun h => (mem_filter.mp h).2,fun e => mem_filter.mpr ⟨?_,e⟩⟩
  obtain ⟨p,j,i,h,rfl⟩ := e
  exact mem_image.mpr ⟨⟨p^(j+1),i⟩,mem_product.mpr ⟨mem_Icc.mpr
    ⟨pow_pos h.prime.pos _,h.small⟩,mem_range.mpr
    (Nat.lt_of_succ_lt (h.index.trans_le h.prime_le))⟩,rfl⟩

theorem card_le (n : ℕ) (M : Scope) : (base n M).card ≤ n^2 := by
  unfold base
  apply (card_filter_le _ _).trans
  apply card_image_le.trans
  rw [card_product,card_range,Nat.card_Icc,pow_two]
  simp

theorem low_bounds (hm : ∀ p ∈ M, Nat.Prime p)
    (hn : 2^stride M ≤ n) (h : m ∈ base n M) : 1 < m ∧ m ≤ n^3 := by
  obtain ⟨p,j,i,hr,rfl⟩ := mem_base.mp h
  refine ⟨hr.lower,?_⟩
  rw [pow_succ',pow_two]
  exact Nat.mul_le_mul hr.small (tag_le hm hn (hr.index.le.trans hr.prime_le))

theorem low_reads (hm : ∀ p ∈ M, Nat.Prime p) (h2 : 2 ∉ M)
    (hn : 2^stride M ≤ n) (h : m ∈ base n M) : m ∣ lowN n M := by
  obtain ⟨p,j,i,hr,rfl⟩ := mem_base.mp h
  exact hr.dvd hm h2 hn

def seat (M : Scope) {N : ℕ} (z : Slot (Alphabet (L:=N))) :=
  label M z.fst.fst.val z.fst.snd.val z.snd.val

theorem fit {T : Scope} {N : ℕ} (incl : T ⊆ base n M) (nz : N ≠ 0)
    (div : ∀ m ∈ T, m ∣ N) : T.card ≤ cost N := by
  have incl' : T ⊆ univ.image (seat M (N:=N)) := by
    intro m hm
    obtain ⟨p,j,i,h,rfl⟩ := mem_base.mp (incl hm)
    have hpn := h.prime_dvd.trans (div _ hm)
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
end Erdos1189.Dense.Dl
