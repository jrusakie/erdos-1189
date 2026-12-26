import Erdos1189.DlClock
import Erdos1189.DlScale
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Powerset

/-! Small divisors with room to reserve every lower prime power. -/
namespace Erdos1189.Dense
open Finset Filter
open scoped Classical
noncomputable section

namespace Dl
def tagPool (n : ℕ) (M : Scope) (d : ℕ) := (Icc 1 (n*d)).filter fun m => m ∣ lowN n M

variable {n d s J : ℕ} {M : Scope}

theorem band_tags (small : M.sup id ≤ s) (low : 32^(s+1) ≤ n)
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
        have le : p ≤ M.sup id := le_sup (f:=id) hin
        have := Supply.exp_bound s
        omega
      exact Nat.mem_primeFactors.mpr ⟨pp,(prime_dvd_lowN pp).mpr ⟨ub.trans low,out⟩,lowN_ne _ _⟩
    exact (Finset.prod_dvd_prod_of_subset _ _ id sub').trans (Nat.prod_primeFactors_dvd _)
  have cmp := card_le_card incl
  rw [card_image_of_injOn inj] at cmp
  simpa only [P,card_powersetCard] using cmp

theorem quota (K : ℕ) (M : Scope) : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, d ≤ n^K →
    d ≤ (tagPool n M d).card := by
  filter_upwards [quota_band K (M.sup id)] with n h
  intro d hd
  by_cases z : d = 0
  · rw [z]; exact Nat.zero_le _
  obtain ⟨s,hs,low,ub,le⟩ := h d (Nat.pos_of_ne_zero z) hd
  exact le.trans (band_tags hs low ub)

theorem reserve (hn : 1 ≤ n) (le : n ≤ d) :
    lowPool n M ⊆ tagPool n M d ∧ (lowPool n M).card ≤ d := by
  constructor
  · intro t ht
    obtain ⟨⟨a,b⟩,_⟩ := mem_lowPool.mp ht
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨a,b.trans (Nat.le_mul_of_pos_right _ (hn.trans le))⟩,
      low_dvd ht⟩
  apply (card_filter_le _ _).trans
  rw [Nat.card_Icc]
  simpa using le

theorem reserve_pow (hn : 1 ≤ n) {q e : ℕ} (hq : q.Prime) (hd : q^e ∣ lowN n M) :
    q^e ∈ lowPool n M := by
  by_cases ez : e = 0
  · rw [ez,pow_zero]
    exact mem_lowPool.mpr ⟨⟨by decide,hn⟩,fun p _ hp => hp.not_dvd_one⟩
  obtain ⟨le,out⟩ := (pow_dvd_lowN_iff hq (Nat.pos_of_ne_zero ez)).mp hd
  refine mem_lowPool.mpr ⟨⟨pow_pos hq.pos _,le⟩,fun p hp pp dv => ?_⟩
  exact out ((Nat.prime_dvd_prime_iff_eq pp hq).mp (pp.dvd_of_dvd_pow dv) ▸ hp)
end Dl

theorem dense_tags (D : ℕ) (M : Scope) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, d ≤ n^(600*D) →
      ∃ T : Scope, T.card = d ∧ (∀ t ∈ T, t ∣ lowN n M ∧ t ≤ n*d) ∧
        (n ≤ d → ∀ q : ℕ, Nat.Prime q → ∀ e : ℕ, q^e ∣ lowN n M → ∃ t ∈ T, q^e ∣ t) := by
  filter_upwards [Dl.quota (600*D) M,eventually_ge_atTop 1] with n full hn
  intro d hd
  have spec {T : Scope} (sub : T ⊆ Dl.tagPool n M d) : ∀ t ∈ T, t ∣ lowN n M ∧ t ≤ n*d := by
    intro t ht
    obtain ⟨a,b⟩ := mem_filter.mp (sub ht)
    exact ⟨b,(mem_Icc.mp a).2⟩
  by_cases le : n ≤ d
  · obtain ⟨hs,hc⟩ := Dl.reserve (M:=M) hn le
    obtain ⟨T,lo,hi,card⟩ := exists_subsuperset_card_eq hs hc (full d hd)
    exact ⟨T,card,spec hi,fun _ q hq e he =>
      ⟨q^e,lo (Dl.reserve_pow hn hq he),dvd_refl _⟩⟩
  obtain ⟨T,hi,card⟩ := exists_subset_card_eq (full d hd)
  exact ⟨T,card,spec hi,fun h => (le h).elim⟩

end
end Erdos1189.Dense
