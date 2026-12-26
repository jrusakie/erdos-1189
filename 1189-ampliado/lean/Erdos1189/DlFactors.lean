import Erdos1189.DlClock

/-! The multiplier of a lower row can always be made with bounded 2-part
and a smaller odd factor congruent to one at every marker. -/
namespace Erdos1189.Dense.Dl
open Finset
open scoped Classical
noncomputable section

def stride (M : Scope) := 2 * volume M
def oddPart (M : Scope) (i : ℕ) := stride M * (i / stride M) + 1
def tag (M : Scope) (i : ℕ) := 2^(i % stride M) * oddPart M i

variable {M : Scope} {n i p q j : ℕ}

theorem stride_pos (hm : ∀ p ∈ M, Nat.Prime p) : 0 < stride M :=
  Nat.mul_pos (by decide) (Finset.prod_pos fun p h => (hm p h).pos)

theorem oddPart_pos (M : Scope) (i : ℕ) : 0 < oddPart M i := Nat.succ_pos _
theorem oddPart_le (M : Scope) (i : ℕ) : oddPart M i ≤ i+1 :=
  Nat.succ_le_succ (Nat.mul_div_le i _)

theorem oddPart_free (i : ℕ) (hp : p.Prime) (hd : p ∣ stride M) : ¬ p ∣ oddPart M i := by
  intro h
  have d := Nat.dvd_sub h (hd.trans (dvd_mul_right _ (i / stride M)))
  rw [oddPart,Nat.add_sub_cancel_left] at d
  exact hp.not_dvd_one d

theorem oddPart_odd (M : Scope) (i : ℕ) : ¬ 2 ∣ oddPart M i :=
  oddPart_free i Nat.prime_two (dvd_mul_right _ _)

theorem tag_pos (M : Scope) (i : ℕ) : 0 < tag M i :=
  Nat.mul_pos (pow_pos (by decide) _) (oddPart_pos _ _)

theorem tag_two (M : Scope) (i : ℕ) : (tag M i).factorization 2 = i % stride M := by
  rw [tag,Nat.factorization_mul (pow_ne_zero _ (by decide)) (oddPart_pos _ _).ne',
    Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (oddPart_odd M i),add_zero]

theorem tag_injective (M : Scope) : Function.Injective (tag M) := by
  intro i j e
  have h : i % stride M = j % stride M := by rw [← tag_two,← tag_two,e]
  rw [tag,tag,h] at e
  have Ho := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) e
  unfold oddPart at Ho
  have hi := Nat.mod_add_div i (stride M)
  have hj := Nat.mod_add_div j (stride M)
  omega

theorem tag_small (hi : i+1 < p) (hq : q.Prime) (hd : q ∣ tag M i) : q < p := by
  rcases hq.dvd_mul.mp hd with d|d
  · have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow d)
    by_cases h : i = 0
    · simp [h,hq.not_dvd_one] at d
    omega
  · exact (Nat.le_of_dvd (oddPart_pos M i) d).trans_lt ((oddPart_le M i).trans_lt hi)

theorem tag_coprime (hp : p.Prime) (hi : i+1 < p) : p.Coprime (tag M i) :=
  hp.coprime_iff_not_dvd.mpr fun h => (lt_irrefl p) (tag_small hi hp h)

theorem tag_le (hm : ∀ p ∈ M, Nat.Prime p) (hn : 2^stride M ≤ n) (hi : i+1 ≤ n) : tag M i ≤ n*n :=
  Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) (Nat.mod_lt i (stride_pos hm) |>.le)).trans hn) ((oddPart_le _ _).trans hi)

theorem tag_dvd (hm : ∀ p ∈ M, Nat.Prime p) (h2 : 2 ∉ M)
    (hn : 2^stride M ≤ n) (hi : i+1 ≤ n) : tag M i ∣ lowN n M := by
  apply ((Nat.prime_two.coprime_iff_not_dvd.mpr (oddPart_odd M i)).pow_left _).mul_dvd_of_dvd_of_dvd
  · refine (pow_dvd_pow 2 (Nat.mod_lt i (stride_pos hm)).le).trans ?_
    exact (pow_dvd_lowN_iff Nat.prime_two (stride_pos hm)).mpr ⟨hn,h2⟩
  refine low_dvd (mem_lowPool.mpr ⟨⟨oddPart_pos _ _,(oddPart_le _ _).trans hi⟩,?_⟩)
  intro q hq hpr
  exact oddPart_free i hpr ((dvd_prod_of_mem id hq).trans (dvd_mul_left _ _))

end
end Erdos1189.Dense.Dl
