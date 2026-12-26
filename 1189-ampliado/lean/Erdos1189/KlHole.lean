import Erdos1189.KlBase

/-! The lower one-hole argument with the new tags. -/
namespace Erdos1189.Dense.Kl
open Finset Filter Low
open scoped Classical
noncomputable section

variable {M T : Scope} {n i p q j k r m : ℕ}

theorem Ready.outside (s : Ready n M) : lowN n M ∉ base n M :=
  fun h => s.large.not_ge (s.legal h).2

theorem Ready.period_big (s : Ready n M) : 1 < lowN n M := by
  exact lt_of_le_of_lt (one_le_pow₀ s.pos) s.large

theorem Ready.hole (s : Ready n M) (sub : T ⊆ base n M) (a : ℕ → ℤ) :
    ∃ z, Miss T a z := by
  by_contra h
  unfold Miss at h
  push Not at h
  exact fails sub ⟨fun _ hm => (s.legal (sub hm)).1,a,h⟩

theorem Ready.complete (s : Ready n M) {a : ℕ → ℤ} (sub : T ⊆ base n M)
    (one : ∀ x y, Miss T a x → Miss T a y → x ≡ y [ZMOD lowN n M]) : T = base n M := by
  obtain ⟨z,hz⟩ := s.hole sub a
  let N := lowN n M
  have hn : N ∉ T := fun h => s.outside (sub h)
  have hc : IsCoveringSet (insert N T) := by
    refine ⟨fun m hm => ?_,fun m => if m = N then z else a m,fun x => ?_⟩
    · rcases mem_insert.mp hm with rfl|h
      · exact s.period_big
      · exact (s.legal (sub h)).1
    by_cases h : Miss T a x
    · exact ⟨N,mem_insert_self ..,by simpa using one _ _ h hz⟩
    unfold Miss at h
    push Not at h
    obtain ⟨m,hm,hit⟩ := h
    have ne : m ≠ N := by rintro rfl; contradiction
    exact ⟨m,mem_insert_of_mem hm,by simpa [ne] using hit⟩
  obtain ⟨S,hS,c⟩ := reduce_to_irreducible hc
  have u : N ∈ S := by
    by_contra bad
    have incl : S ⊆ T := by
      intro m hm
      rcases mem_insert.mp (hS hm) with rfl|h
      · contradiction
      · exact h
    exact fails (incl.trans sub) c.1
  have d : period S = N := by
    refine Nat.dvd_antisymm (lcm_dvd fun m hm => ?_) (divides_period u)
    rcases mem_insert.mp (hS hm) with rfl|h
    · exact dvd_refl _
    · exact s.read (sub h)
  have sc := simpson c
  rw [d] at sc
  have st := card_le_card hS
  rw [card_insert_of_notMem hn] at st
  have sb : (base n M).card ≤ cost N := fit (Subset.refl _) (lowN_ne _ _) fun _ hm => s.read hm
  exact eq_of_subset_of_card_le sub (by omega)

def Centered (n : ℕ) (M : Scope) (c : ℕ → ℕ) : Prop :=
  ∀ p j i, Dl.Row n M p j i →
    c (label n M p j i) ≡ p^j * (i+1) [MOD p^(j+1)] ∧ tag n M p i ∣ c (label n M p j i)

theorem Ready.centers (s : Ready n M) : ∃ c, Centered n M c := by
  have H (m : ℕ) : ∃ a : ℕ, ∀ p j i, Dl.Row n M p j i → label n M p j i = m →
      a ≡ p^j * (i+1) [MOD p^(j+1)] ∧ tag n M p i ∣ a := by
    by_cases h : m ∈ base n M
    · obtain ⟨p,j,i,hr,rfl⟩ := mem_base.mp h
      obtain ⟨a,ha,hd⟩ := Nat.chineseRemainder
        ((s.coprime hr).pow_left (j+1)) (p^j*(i+1)) 0
      refine ⟨a,?_⟩
      intro q k r h' e
      obtain ⟨rfl,rfl,rfl⟩ := s.unique h' hr e
      exact ⟨ha,Nat.modEq_zero_iff_dvd.mp hd⟩
    exact ⟨0,fun p j i hr e => (h (mem_base.mpr ⟨p,j,i,hr,e⟩)).elim⟩
  choose c hc using H
  exact ⟨c,fun p j i hr => hc _ p j i hr rfl⟩

variable {c : ℕ → ℕ}

theorem Ready.missed_nat (s : Ready n M) (hc : Centered n M c) (z : ℕ)
    (miss : ∀ m ∈ base n M, ¬ z ≡ c m [MOD m]) : lowN n M ∣ z := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro e
    induction e with
    | zero => simp
    | succ j inner =>
      intro hp hd
      obtain ⟨cut,free⟩ := (pow_dvd_lowN_iff hp (Nat.succ_pos j)).mp hd
      have prev := inner hp ((pow_dvd_pow p (Nat.le_succ j)).trans hd)
      obtain ⟨w,hw⟩ := prev
      by_cases hw0 : w % p = 0
      · rw [hw,pow_succ]
        exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero hw0)
      let i := w % p - 1
      have ei : i+1 = w % p := Nat.sub_add_cancel (Nat.pos_of_ne_zero hw0)
      have hi : i+1 < p := ei.trans_lt (Nat.mod_lt w hp.pos)
      have r : Dl.Row n M p j i := ⟨hp,free,cut,hi⟩
      have div : tag n M p i ∣ z := by
        rw [Nat.dvd_iff_prime_pow_dvd_dvd]
        rintro q (_|k) hq dq
        · simp
        have small := (s.info r).2.2 q hq ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans dq)
        exact ih q small _ hq (dq.trans (s.info r).2.1)
      obtain ⟨h₁,h₂⟩ := hc _ _ _ r
      exfalso
      apply miss _ (mem_base.mpr ⟨p,j,i,r,rfl⟩)
      rw [show label n M p j i = p^(j+1) * tag n M p i from rfl,
        ← Nat.modEq_and_modEq_iff_modEq_mul ((s.coprime r).pow_left _)]
      refine ⟨Nat.ModEq.trans ?_ h₁.symm,(Nat.modEq_zero_iff_dvd.mpr div).trans
        (Nat.modEq_zero_iff_dvd.mpr h₂).symm⟩
      rw [hw,pow_succ,ei]
      exact Nat.ModEq.mul_left' _ (show w ≡ w % p [MOD p] from (Nat.mod_mod _ _).symm)

theorem Ready.missed (s : Ready n M) (hc : Centered n M c) (z : ℤ)
    (miss : Miss (base n M) (fun m => ↑(c m)) z) : z ≡ 0 [ZMOD lowN n M] := by
  let w := (z % (lowN n M : ℤ)).toNat
  have he : (w : ℤ) ≡ z [ZMOD lowN n M] := by
    have nz : (lowN n M : ℤ) ≠ 0 := by exact_mod_cast lowN_ne n M
    unfold w
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ nz)]
    exact Int.emod_emod _ _
  apply he.symm.trans
  rw [Int.modEq_zero_iff_dvd,Int.natCast_dvd_natCast]
  apply s.missed_nat hc
  intro m hm hit
  apply miss m hm
  exact (he.symm.of_dvd (by exact_mod_cast s.read hm)).trans (Int.natCast_modEq_iff.mpr hit)

end
end Erdos1189.Dense.Kl
