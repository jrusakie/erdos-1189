import Erdos1189.KlScale

/-! Tags whose prime factors are below the current prime. All
subsets of one early band give tags even in the middle range,
where entire intervals of primes are occupied by markers. -/
namespace Erdos1189.Dense.Kl
open Finset Filter Real
open scoped Classical
noncomputable section

variable {S T M R : Scope} {n t p q H D s : ℕ}

def options (n : ℕ) (M : Scope) (p : ℕ) : Scope :=
  (Icc 1 (n^2)).filter fun a => a ∣ lowN n M ∧ ∀ q : ℕ, Nat.Prime q → q ∣ a → q < p

theorem mem_options : t ∈ options n M p ↔
    (0 < t ∧ t ≤ n^2) ∧ t ∣ lowN n M ∧ ∀ q : ℕ, Nat.Prime q → q ∣ t → q < p := by
  rw [options,mem_filter,mem_Icc]
  rfl

theorem small_options (hm : Zone D M) (hp : p ≤ 2^(D^2)) (pn : p ≤ n) :
    p-1 ≤ (options n M p).card := by
  have sub : Icc 1 (p-1) ⊆ options n M p := by
    intro t ht
    obtain ⟨a,b⟩ := mem_Icc.mp ht
    have l : t < p := by omega
    refine mem_options.mpr ⟨⟨a,(l.le.trans pn).trans (Nat.le_self_pow (by decide) _)⟩,
      low_dvd (mem_lowPool.mpr ⟨⟨a,l.le.trans pn⟩,?_⟩),fun _ _ d =>
        lt_of_le_of_lt (Nat.le_of_dvd a d) l⟩
    exact fun q hq _ d => (hm q hq).2.1.not_ge ((Nat.le_of_dvd a d).trans (l.le.trans hp))
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card sub

theorem prod_low {U : Scope} (pr : ∀ q ∈ U, Nat.Prime q)
    (low : ∀ q ∈ U, q ≤ n ∧ q ∉ M) :
    volume U ∣ lowN n M := by
  have sub : U ⊆ (lowN n M).primeFactors := fun q hq => Nat.mem_primeFactors.mpr
    ⟨pr q hq,(prime_dvd_lowN (pr q hq)).mpr (low q hq), lowN_ne _ _⟩
  exact (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd _)

theorem product_options {T : Finset Scope}
    (pr : ∀ U ∈ T, ∀ q ∈ U, Nat.Prime q ∧ q < p ∧ q ∉ M)
    (pn : p ≤ n) (le : ∀ U ∈ T, volume U ≤ n^2) :
    T.card ≤ (options n M p).card := by
  have prime {U : Scope} (h : U ∈ T) : ∀ q ∈ U, Nat.Prime q := fun q b => (pr U h q b).1
  have recover {U : Scope} (h : U ∈ T) : (volume U).primeFactors = U :=
    Nat.primeFactors_prod (prime h)
  have inj : Set.InjOn volume T := by
    intro a ha b hb e
    exact (recover ha).symm.trans ((congrArg Nat.primeFactors e).trans (recover hb))
  have sub : T.image volume ⊆ options n M p := by
    intro t ht
    obtain ⟨U,h,rfl⟩ := mem_image.mp ht
    have pos : 0 < volume U := prod_pos fun q hq => (prime h q hq).pos
    refine mem_options.mpr ⟨⟨pos,le U h⟩,
      prod_low (prime h) (fun q b => ⟨(pr U h q b).2.1.le.trans pn,(pr U h q b).2.2⟩),?_⟩
    intro q hq d
    have qq := Nat.mem_primeFactors.mpr ⟨hq,d,pos.ne'⟩
    rw [recover h] at qq
    exact (pr U h q qq).2.1
  exact (card_image_of_injOn inj).symm.le.trans (card_le_card sub)

theorem middle_options (dp : 10 ≤ D) (hn : 2^(D^1000) ≤ n) (hm : Zone D M)
    (rich : D^220 ≤ (Supply.band 32 D).card) (lo : 2^(D^2) < p)
    (up : p ≤ 2^(D^220)) (pn : p ≤ n) :
    p ≤ (options n M p).card := by
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq rich
  have b : p ≤ A.powerset.card := by rwa [card_powerset, sz]
  refine b.trans (product_options ?_ pn ?_)
  · intro U hU q hq
    obtain ⟨pr,_,le⟩ := Supply.mem_band.mp (sub (mem_powerset.mp hU hq))
    have top := le.trans (small_power dp)
    exact ⟨pr,top.trans_lt lo,fun e => (hm _ e).2.1.not_ge top⟩
  intro U hU
  have sub' := mem_powerset.mp hU
  calc
    volume U ≤ ∏ _q ∈ U, (32:ℕ)^(D+1) :=
      prod_le_prod fun i hi => (Supply.mem_band.mp (sub (sub' hi))).2.2
    _ ≤ (32^(D+1))^(D^220) := by
      rw [prod_const, ←sz]
      exact Nat.pow_le_pow_right (by positivity) (card_le_card sub')
    _ ≤ n^2 := (base_limit dp hn).trans (Nat.le_self_pow (by decide) _)

theorem later_options (dp : 10 ≤ D) (hm : Zone D M)
    (rich : ∀ a ≥ D^210, (32^(a+2))^2 ≤ 32^a * (Supply.band 32 a).card.choose 2)
    (lo : 2^(D^220) < p) (pn : p ≤ n) : p ≤ (options n M p).card := by
  have h : 32^(D^210+1) ≤ p-1 := Nat.le_sub_one_of_lt ((later_limit dp).trans_lt lo)
  have z : p-1 ≠ 0 := (lt_of_lt_of_le (by positivity) h).ne'
  let a := Nat.log 32 (p-1) - 1
  have lc : D^210+1 ≤ Nat.log 32 (p-1) := (Nat.le_log_iff_pow_le (by decide) z).mpr h
  have la : D^210 ≤ a := Nat.le_sub_one_of_lt lc
  have ea : a+1 = Nat.log 32 (p-1) := Nat.sub_add_cancel (by omega)
  have bot : 32^(a+1) < p := by
    have le : 32^(a+1) ≤ p-1 := by rw [ea]; exact Nat.pow_log_le_self _ z
    omega
  have top : p ≤ 32^(a+2) := by
    rw [show a+2 = (Nat.log 32 (p-1)).succ by omega]
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 32) (p-1)
    omega
  have cnt : p ≤ ((Supply.band 32 a).powersetCard 2).card := by
    rw [card_powersetCard]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 32^a by positivity)
    refine le_trans ?_ (rich _ la)
    rw [pow_two]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) top
  refine cnt.trans (product_options ?_ pn ?_)
  · intro U hU q hq
    obtain ⟨pr,lb,ub⟩ := Supply.mem_band.mp ((mem_powersetCard.mp hU).1 hq)
    have hq' := (later_large dp (le_refl 210)).trans
      (Nat.pow_le_pow_right (by decide) la)
    exact ⟨pr,ub.trans_lt bot,fun m => lb.not_ge ((hm _ m).2.2.trans hq')⟩
  intro U hU
  obtain ⟨s',c⟩ := mem_powersetCard.mp hU
  calc
    volume U ≤ ∏ _q ∈ U, n :=
      prod_le_prod fun i hi => (Supply.mem_band.mp (s' hi)).2.2.trans (bot.le.trans pn)
    _ = _ := by rw [prod_const,c]
end
end Erdos1189.Dense.Kl
