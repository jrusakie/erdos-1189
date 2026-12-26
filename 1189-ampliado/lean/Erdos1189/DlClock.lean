import Erdos1189.DenseStock
import Erdos1189.Holes

/-! A period with the marker primes removed. -/
namespace Erdos1189.Dense
open Finset
open scoped Classical
noncomputable section

def lowPool (n : ℕ) (M : Scope) : Scope :=
  (Icc 1 n).filter fun a => ∀ p ∈ M, Nat.Prime p → ¬ p ∣ a

def lowN (n : ℕ) (M : Scope) := (lowPool n M).lcm id

def dlGood (n l : ℕ) (f : ℕ → Scope) (t : ℕ) : Prop :=
  ∃ (b : ℕ) (S : Scope), b ∣ lowN n (markers l f) ∧ Upper n (markers l f) S ∧
    Reads l f S ∧ t = b * volume S

variable {p e n a : ℕ} {M : Scope}

theorem mem_lowPool : a ∈ lowPool n M ↔
    (0 < a ∧ a ≤ n) ∧ ∀ p ∈ M, Nat.Prime p → ¬ p ∣ a := by
  rw [lowPool,mem_filter,mem_Icc]
  rfl

theorem lowN_ne (n : ℕ) (M : Scope) : lowN n M ≠ 0 :=
  lcm_ne_zero_iff.mpr fun _ h => ne_of_gt (mem_lowPool.mp h).1.1

theorem low_dvd (ha : a ∈ lowPool n M) : a ∣ lowN n M := dvd_lcm ha

theorem pow_dvd_lowN_iff (hp : p.Prime) (he : 0 < e) :
    p^e ∣ lowN n M ↔ p^e ≤ n ∧ p ∉ M := by
  constructor
  · intro hd
    have H := (hp.pow_dvd_iff_le_factorization (lowN_ne _ _)).mp hd
    have H' : e-1 < (lowN n M).factorization p := by omega
    unfold lowN at H'
    rw [factorization_lcm (f:=id) (fun m (hm : m ∈ lowPool n M) =>
      ne_of_gt (mem_lowPool.mp hm).1.1),Finset.lt_sup_iff] at H'
    obtain ⟨m,hm,hl⟩ := H'
    obtain ⟨⟨mp,ml⟩,free⟩ := mem_lowPool.mp hm
    change e-1 < m.factorization p at hl
    have d := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt mp)).mpr (by omega : e ≤ m.factorization p)
    exact ⟨(Nat.le_of_dvd mp d).trans ml,fun h => free p h hp ((dvd_pow_self _ he.ne').trans d)⟩
  · rintro ⟨hl,hm⟩
    refine low_dvd (mem_lowPool.mpr ⟨⟨pow_pos hp.pos _,hl⟩,?_⟩)
    intro q hq hpr hd
    exact hm ((Nat.prime_dvd_prime_iff_eq hpr hp).mp (hpr.dvd_of_dvd_pow hd) ▸ hq)

theorem prime_dvd_lowN (hp : p.Prime) : p ∣ lowN n M ↔ p ≤ n ∧ p ∉ M := by
  simpa only [pow_one] using (pow_dvd_lowN_iff (n:=n) (M:=M) hp (by decide : 0 < 1))

theorem upper_free {S : Scope} (h : Upper n M S) (hp : p ∈ S) : ¬ p ∣ lowN n M := by
  obtain ⟨pr,hp'⟩ := h.2 p hp
  intro hd
  obtain ⟨le,out⟩ := (prime_dvd_lowN pr).mp hd
  exact hp'.elim (not_lt.mpr le) out

end
end Erdos1189.Dense
