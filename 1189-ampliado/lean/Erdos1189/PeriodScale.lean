import Erdos1189.Supply
import Erdos1189.Cycles

/-! The period of every subpool is at most exponential in the square
root of the height. The available digit cost at a linear cutoff is
sublinear, uniformly even over the full capped pool. -/
namespace Erdos1189.Grid
open Finset Filter
variable {U A : Mask} {k x p a L : ℕ}

def rootScale (x : ℕ) := Nat.log 32 x / 2 + 1

theorem scale_bounds (hx : x ≠ 0) :
    x ≤ (32^rootScale x)^2 ∧ 32^rootScale x ≤ 32*Nat.sqrt x := by
  constructor
  · rw [←pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 32) x).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold rootScale; omega))
  · rw [rootScale,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.le_sqrt'.mpr (by
      rw [←pow_mul]
      exact (Nat.pow_le_pow_right (by decide) (show Nat.log 32 x / 2 * 2 ≤ Nat.log 32 x
        by omega)).trans (Nat.pow_log_le_self _ hx)))

theorem scale_supply : ∀ᶠ x : ℕ in atTop,
    (32^rootScale x).primeCounting * (5*rootScale x) ≤ 4 * 32^rootScale x := by
  obtain ⟨a,h⟩ := eventually_atTop.1 Supply.coarse_upper
  filter_upwards [eventually_ge_atTop (32^(2*a))] with x hx
  have := Nat.le_log_of_pow_le (by decide) hx
  exact h _ (by unfold rootScale; omega)

theorem power_witness (v : ∀ d ∈ U, 1 < d) (m : p ∈ (period U).primeFactors) :
    ∃ d ∈ U, p ∈ d.primeFactors ∧ (period U).factorization p = d.factorization p := by
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp m
  have pos := pr.factorization_pos_of_dvd (period_ne v) dv
  have e := factorization_lcm (s:=U) (f := id) (fun d hd =>
    ne_of_gt (Nat.zero_lt_one.trans (v d hd))) p
  have t : U.Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no,period,lcm_empty] at pos
    simp at pos
  obtain ⟨d,h,q⟩ := exists_mem_eq_sup U t (fun d => d.factorization p)
  have f : (period U).factorization p = d.factorization p := e.trans q
  exact ⟨d,h,by rw [←Nat.support_factorization,Finsupp.mem_support_iff,←f]; omega,f⟩

theorem small_period : ∀ᶠ x : ℕ in atTop, ∀ U ⊆ pool x,
    period U ≤ 2^(256 * Nat.sqrt x) := by
  filter_upwards [scale_supply,eventually_ne_atTop 0] with x h xt
  intro U sub
  have v (d) (m : d ∈ U) : 1 < d := (mem_Icc.mp (mem_filter.mp (sub m)).1).1
  let a := rootScale x
  obtain ⟨lo,up⟩ := scale_bounds xt
  have inc : (period U).primeFactors ⊆ Nat.primesLE (32^a) := by
    intro p m
    obtain ⟨d,e,u,_⟩ := power_witness v m
    exact Nat.mem_primesLE.mpr ⟨(Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      (((mem_filter.mp (sub e)).2 p u).trans lo),(Nat.mem_primeFactors.mp u).1⟩
  have sz := card_le_card inc
  rw [Nat.primesLE_card_eq_primeCounting] at sz
  have lb (p) (m : p ∈ (period U).primeFactors) :
      p ^ (period U).factorization p ≤ 2^(10*a) := by
    obtain ⟨d,e,_,eq⟩ := power_witness v m
    have le := Nat.le_of_dvd (Nat.zero_lt_one.trans (v _ e)) (Nat.ordProj_dvd d p)
    have g := le.trans ((mem_Icc.mp (mem_filter.mp (sub e)).1).2.trans lo)
    rw [eq,show 10*a = 5*a*2 by omega,pow_mul,pow_mul 2 5,show (2:ℕ)^5=32 by decide]
    exact g
  have z : ((period U).primeFactors.card)*(5*a) ≤ 4*32^a :=
    (Nat.mul_le_mul_right _ sz).trans h
  calc
    _ = ∏ p ∈ (period U).primeFactors,p^(period U).factorization p :=
      Nat.prod_primeFactors_pow_factorization (period_ne v)
    _ ≤ ∏ _p ∈ (period U).primeFactors,2^(10*a) := prod_le_prod lb
    _ ≤ _ := by
      rw [prod_const,←pow_mul,show 10*a*(period U).primeFactors.card =
        2*((period U).primeFactors.card*(5*a)) by ring]
      change 32^a ≤ _ at up
      exact Nat.pow_le_pow_right (by decide) (by omega)


theorem price_square (hp : 2 ≤ p) (e : ℕ) :
    (e * (p-1))^2 ≤ 4 * p^(e+1) := by
  have sqr (j : ℕ) : j^2 ≤ 4 * p^(j-1) := by
    by_cases small : j < 3
    · have h : 0 < p ^ (j-1) := by positivity
      have l := Nat.pow_le_pow_left (show j ≤ 2 by omega) 2
      omega
    push Not at small
    induction j, small using Nat.le_induction with
    | base =>
      have l := Nat.pow_le_pow_left hp (3-1)
      omega
    | succ j m ih =>
      rw [show j+1-1=j-1+1 by omega,pow_succ p]
      have h := Nat.mul_le_mul_right (p^(j-1)) hp
      nlinarith
  by_cases z : e = 0
  · simp [z]
  rw [mul_pow]
  refine (Nat.mul_le_mul (sqr e) (Nat.pow_le_pow_left (Nat.sub_le p 1) 2)).trans ?_
  rw [mul_assoc, ←pow_add,show e-1+2=e+1 by omega]

theorem low_cost : ∀ᶠ x : ℕ in atTop, ∀ L : ℕ, (∀ p ∈ L.primeFactors,
    p^(L.factorization p+1) ≤ x) → cost L * Nat.log 32 x ≤ 4096*x := by
  filter_upwards [scale_supply,eventually_ne_atTop 0] with x h xt
  intro L bound
  let a := rootScale x
  obtain ⟨lo,up⟩ := scale_bounds xt
  have inc : L.primeFactors ⊆ Nat.primesLE (32^a) := by
    intro p m
    obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp m
    have le := pr.factorization_pos_of_dvd ne dv
    have small : p^2 ≤ p^(L.factorization p+1) := Nat.pow_le_pow_right pr.pos (by omega)
    exact Nat.mem_primesLE.mpr ⟨(Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      (small.trans ((bound p m).trans lo)),pr⟩
  have sz := card_le_card inc
  rw [Nat.primesLE_card_eq_primeCounting] at sz
  have lb (p) (m : p ∈ L.primeFactors) :
      L.factorization p*(p-1) ≤ 2*32^a := by
    rw [←Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0),mul_pow 2]
    exact (price_square (Nat.mem_primeFactors.mp m).1.two_le _).trans
      (Nat.mul_le_mul_left 4 ((bound p m).trans lo))
  have g : cost L ≤ L.primeFactors.card*(2*32^a) := by
    simpa only [sum_const,smul_eq_mul,cost] using sum_le_sum lb
  have z : L.primeFactors.card * (5*a) ≤ 4*32^a := (Nat.mul_le_mul_right _ sz).trans h
  have le : Nat.log 32 x ≤ 2*a := by unfold a rootScale; omega
  calc
    _ ≤ L.primeFactors.card*(2*32^a)*(2*a) := Nat.mul_le_mul g le
    _ ≤ L.primeFactors.card*(5*a)*32^a := by
      rw [show L.primeFactors.card*(2*32^a)*(2*a) = L.primeFactors.card*(4*a)*32^a by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ ≤ 4*(32*Nat.sqrt x)^2 := by
      rw [sq,← mul_assoc 4]
      exact Nat.mul_le_mul (z.trans (Nat.mul_le_mul_left 4 up)) up
    _ ≤ _ := by
      rw [mul_pow,← mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.sqrt_le' x)

end Erdos1189.Grid
