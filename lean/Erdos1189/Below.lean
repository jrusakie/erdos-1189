import Erdos1189.Forcing

/-! A gap at small heights. These particular obstructions do not
assume that optimal sets form a monotone sequence in the size. -/
namespace Erdos1189.Small
open Finset

def prelim : Finset ℕ := {2,3,4,5,6,8,9,10,12,15,16,18,20,24,30}
def allowed : Finset ℕ := {2,3,4,5,6,8,10,12,15,20,24,30}
def small : Finset ℕ := {2,3,4,6,8,12,24}
def twelve : Finset ℕ := {2,3,4,6,12}

variable {A : Finset ℕ}

theorem prelim_bound (h : IsIrreducibleCoveringSet A) (b : ∀ d ∈ A, d ≤ 35) :
    A ⊆ prelim := by
  intro d hd
  have ht := b d hd
  have hl := h.1.1 d hd
  have rule (p a : ℕ) (hp : p.Prime) (ha : 0 < a) (dv : p^a ∣ d) (lt : 35 < p^(a+1)) :
      d ∈ prelim := False.elim (lt.not_ge
        (power_bound h hp ha (dv.trans (divides_period hd)) b))
  have red : ∀ i ∈ Icc 2 35, i ∈ prelim ∨
      ∃ z ∈ ({(2,5),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1),(29,1),(31,1)} :
        Finset (ℕ × ℕ)), z.1.Prime ∧ 0 < z.2 ∧ z.1^z.2 ∣ i ∧ 35 < z.1^(z.2+1) := by
    decide +kernel
  rcases red d (mem_Icc.mpr ⟨hl,ht⟩) with hw|⟨z,_,hz,ha,hv,hg⟩
  · exact hw
  · exact rule _ _ hz ha hv hg


theorem small_bound (h : IsIrreducibleCoveringSet A) (b : ∀ d ∈ A, d ≤ 35) :
    A ⊆ allowed := by
  have hp := prelim_bound h b
  have no9 := excluded_power h hp (by decide : Nat.Prime 3) (by decide : 0 < 2) (by decide)
  have no16 := excluded_power h hp (by decide : Nat.Prime 2) (by decide : 0 < 4) (by decide)
  have sub : prelim.filter (fun d => ¬3^2 ∣ d ∧ ¬2^4 ∣ d) ⊆ allowed := by decide
  exact fun d hd => sub (mem_filter.mpr ⟨hp hd,fun e => no9 (e.trans (divides_period hd)),
    fun e => no16 (e.trans (divides_period hd))⟩)

theorem five_jump (h : IsIrreducibleCoveringSet A) (b : ∀ d ∈ A, d ≤ 35) :
    A ⊆ small ∨ (30 ∈ A ∧ 9 ≤ A.card) := by
  have ha := small_bound h b
  by_cases dv : 5^1 ∣ period A
  · have forced := forced_power h ha (by decide : Nat.Prime 5) (by decide : 0 < 1) dv (by decide)
    have co := obstruction h ha (by decide : Nat.Prime 5) (by decide : 0 < 1) (by decide) dv
    have e : period (allowed.filter fun d => 5^1 ∣ d) = 60 := by decide
    rw [e] at co
    have sub : ({2,3,5} : Finset ℕ) ⊆ Nat.primeFactors 60 := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> apply Nat.mem_primeFactors.mpr <;> decide
    have lb : ∑ p ∈ ({2,3,5} : Finset ℕ), Nat.factorization 60 p * (p-1) ≤ cost 60 :=
      sum_le_sum_of_subset sub
    have p2 := (Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 60 ≠ 0)).mp
      (by decide : 2^2 ∣ 60)
    have p3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : 60 ≠ 0)).mp
      (by decide : 3^1 ∣ 60)
    have p5 := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization (by decide : 60 ≠ 0)).mp
      (by decide : 5^1 ∣ 60)
    norm_num at lb
    exact Or.inr ⟨forced (by decide), by omega⟩
  have sub : allowed.filter (fun d => ¬5^1 ∣ d) ⊆ small := by decide
  exact Or.inl fun d hd => sub (mem_filter.mpr ⟨ha hd,fun e => dv (e.trans (divides_period hd))⟩)

end Erdos1189.Small
