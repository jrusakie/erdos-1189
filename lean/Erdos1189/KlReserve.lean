import Erdos1189.KlGain
import Erdos1189.DlTags

/-! Uniform divisor supply, including the prime powers when the
quota reaches the lower clock bound. -/
namespace Erdos1189.Dense.Kl
open Finset Filter Real
open scoped Classical
noncomputable section

variable {S T M R : Scope} {n t p q H D s : ℕ}

open Dl
variable {J d : ℕ}

theorem shift_start (dp : 601 ≤ D) :
    (600*D+1)^2 ≤ D^210 ∧ (32^(600*D+1))^(D^210+1) ≤ 2^(D^1000) := by
  have pos : 0 < D := by omega
  have h : 600*D+1 ≤ D^2 := by
    refine le_trans (show 600*D+1 ≤ 601*D by omega) ?_
    exact (Nat.mul_le_mul_right _ dp).trans_eq (pow_two _).symm
  constructor
  · refine (Nat.pow_le_pow_left h _).trans ?_
    rw [←pow_mul]
    exact Nat.pow_le_pow_right pos (by decide)
  rw [power32, ←pow_mul]
  have z : 1 ≤ D^210 := Nat.one_le_pow _ _ pos
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ 5*D^2*(2*D^210) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (by omega)
    _ = 10*D^(2+210) := by rw [pow_add]; ring
    _ ≤ _ := poly_step (by decide) (by omega) pos

theorem quota_band : ∀ᶠ D : ℕ in atTop, ∀ n : ℕ, 2^(D^1000) ≤ n →
    ∀ d : ℕ, 0 < d → d ≤ n^(600*D) →
    ∃ s : ℕ, D^210 ≤ s ∧ 32^(s+1) ≤ n ∧ (32^(s+1))^(600*D+1) ≤ n*d ∧
      d ≤ (Supply.band 32 s).card.choose (600*D+1) := by
  obtain ⟨s₀,rich⟩ := eventually_atTop.1 uniform_gain
  filter_upwards [eventually_ge_atTop s₀,eventually_ge_atTop 601] with D high big
  intro n hgt d dp hd
  let K := 600*D
  let J := K+1
  let B := 32^J
  have hb : 1 < B := one_lt_pow₀ (by decide : 1 < (32:ℕ)) (Nat.succ_ne_zero K)
  have hs₀ : s₀ ≤ D^210 := high.trans (Nat.le_self_pow (by decide) _)
  obtain ⟨hsq,scale⟩ := shift_start big
  have hn : B^(D^210+1) ≤ n := scale.trans hgt
  have np : 0 < n := (pow_pos (by decide : 0 < 2) _).trans_le hgt
  have pn : n*d ≠ 0 := (Nat.mul_pos np dp).ne'
  let s := Nat.log B (n*d) - 1
  have lb : D^210+1 ≤ Nat.log B (n*d) :=
    (Nat.le_log_iff_pow_le hb pn).mpr (hn.trans (Nat.le_mul_of_pos_right _ dp))
  have hs : D^210 ≤ s := Nat.le_sub_one_of_lt lb
  have he : s+1 = Nat.log B (n*d) := Nat.sub_add_cancel (by omega)
  have heq (r : ℕ) : (32^r)^J = B^r := by rw [← pow_mul,Nat.mul_comm]; exact pow_mul _ _ _
  have low : (32^(s+1))^J ≤ n*d := by rw [heq,he]; exact Nat.pow_log_le_self _ pn
  have high : n*d < (32^(s+2))^J := by
    rw [heq,show s+2 = (Nat.log B (n*d)).succ by omega]
    exact Nat.lt_pow_succ_log_self hb _
  have le : 32^(s+1) ≤ n := by
    apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero K)).mp
    rw [pow_succ' n]
    exact low.trans (Nat.mul_le_mul_left _ hd)
  refine ⟨s,hs,le,low,?_⟩
  have lim : 32^s ≤ n := (Nat.pow_le_pow_right (by decide) (Nat.le_succ s)).trans le
  exact Nat.le_of_mul_le_mul_left (high.le.trans ((rich s (hs₀.trans hs) J (Nat.le_sqrt'.mpr (hsq.trans hs))).trans
    (Nat.mul_le_mul_right _ lim))) np

theorem band_tags (small : ∀ p ∈ M, p ≤ 32^s) (low : 32^(s+1) ≤ n)
    (bound : (32^(s+1))^J ≤ n*d) :
    (Supply.band 32 s).card.choose J ≤ (tagPool n M d).card := by
  let P := (Supply.band 32 s).powersetCard J
  have pr {S : Scope} (h : S ∈ P) : ∀ p ∈ S, Nat.Prime p := fun p hp =>
    (Supply.mem_band.mp ((mem_powersetCard.mp h).1 hp)).1
  have recover {S : Scope} (h : S ∈ P) : (volume S).primeFactors = S := Nat.primeFactors_prod (pr h)
  have inj : Set.InjOn volume P := by
    intro S h S' h' e
    exact (recover h).symm.trans ((congrArg Nat.primeFactors e).trans (recover h'))
  have incl : P.image volume ⊆ tagPool n M d := by
    intro t ht
    obtain ⟨S,hS,rfl⟩ := mem_image.mp ht
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hS
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Finset.prod_pos fun p hp => (pr hS p hp).pos,?_⟩,?_⟩
    · calc
        volume S ≤ ∏ _p ∈ S, 32^(s+1) :=
          Finset.prod_le_prod fun i hi => (Supply.mem_band.mp (sub hi)).2.2
        _ ≤ n*d := by rw [prod_const,card]; exact bound
    have sub' : S ⊆ (lowN n M).primeFactors := by
      intro p hp
      obtain ⟨pp,lb,ub⟩ := Supply.mem_band.mp (sub hp)
      have out : p ∉ M := by
        intro hin
        exact lb.not_ge (small p hin)
      exact Nat.mem_primeFactors.mpr ⟨pp,(prime_dvd_lowN pp).mpr ⟨ub.trans low,out⟩,lowN_ne _ _⟩
    exact (Finset.prod_dvd_prod_of_subset _ _ id sub').trans (Nat.prod_primeFactors_dvd _)
  have cmp := card_le_card incl
  rw [card_image_of_injOn inj] at cmp
  simpa only [P,card_powersetCard] using cmp


theorem reserve_supply : ∀ᶠ D : ℕ in atTop, ∀ n : ℕ, 2^(D^1000) ≤ n →
    ∀ M : Scope, Zone D M → Reserve n M (n^(600*D)) := by
  filter_upwards [quota_band,eventually_ge_atTop 10] with D h dp
  intro n hgt M z d hd
  have hn : 1 ≤ n := (pow_pos (by decide : 0 < 2) _).trans_le hgt
  have full : d ≤ (tagPool n M d).card := by
    by_cases zero : d = 0
    · rw [zero]; exact Nat.zero_le _
    obtain ⟨s,hs,low,ub,le⟩ := h n hgt d (Nat.pos_of_ne_zero zero) hd
    exact le.trans (band_tags (fun p hp => (z _ hp).2.2.trans
      ((later_large dp (le_refl 210)).trans
        (Nat.pow_le_pow_right (by decide) hs))) low ub)
  have spec {T : Scope} (sub : T ⊆ Dl.tagPool n M d) : ∀ t ∈ T, t ∣ lowN n M ∧ t ≤ n*d := by
    intro t ht
    obtain ⟨a,b⟩ := mem_filter.mp (sub ht)
    exact ⟨b,(mem_Icc.mp a).2⟩
  by_cases le : n ≤ d
  · obtain ⟨hs,hc⟩ := Dl.reserve (M:=M) hn le
    obtain ⟨T,lo,hi,card⟩ := exists_subsuperset_card_eq hs hc full
    exact ⟨T,card,spec hi,fun _ q hq e he =>
      ⟨q^e,lo (Dl.reserve_pow hn hq he),dvd_refl _⟩⟩
  obtain ⟨T,hi,card⟩ := exists_subset_card_eq full
  exact ⟨T,card,spec hi,fun h => (le h).elim⟩

end
end Erdos1189.Dense.Kl
