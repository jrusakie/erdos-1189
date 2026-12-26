import Erdos1189.KlOptions
import Mathlib.Data.Finset.Sort

/-! The lower period is too large to be a lower row. The slots
can be filled by distinct tags whose prime factors are all smaller. -/
namespace Erdos1189.Dense.Kl
open Finset Filter Real
open scoped Classical
noncomputable section

variable {S T M R : Scope} {n t p q H D s : ℕ}

structure Ready (n : ℕ) (M : Scope) : Prop where
  pos : 1 ≤ n
  room : ∀ p : ℕ, p ≤ n → p-1 ≤ (options n M p).card
  large : n^3 < lowN n M

theorem lower_large (hn : 211 ≤ n) (hm : ∀ p ∈ M, 7 < p) :
    n^3 < lowN n M := by
  let f (p : ℕ) := p^(Nat.log p n)
  have le (p : ℕ) (hp : Nat.Prime p) : n ≤ p * f p := by
    have := Nat.lt_pow_succ_log_self hp.one_lt n
    rw [pow_succ'] at this
    exact this.le
  have div (p : ℕ) (hp : Nat.Prime p) (e : p ≤ 7) : f p ∣ lowN n M := by
    by_cases z : Nat.log p n = 0
    · simp [f,z]
    exact (pow_dvd_lowN_iff hp (Nat.pos_of_ne_zero z)).mpr
      ⟨Nat.pow_log_le_self _ (by omega),fun h => (hm _ h).not_ge e⟩
  have co {p q : ℕ} (h : Nat.Coprime p q) : Nat.Coprime (f p) (f q) :=
    (h.pow_left _).pow_right _
  have product : f 2 * (f 3 * (f 5 * f 7)) ∣ lowN n M := by
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (div 2 (by decide) (by decide))
    · apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (div 3 (by decide) (by decide))
      · exact (co (p:=5) (q:=7) (by decide)).mul_dvd_of_dvd_of_dvd
          (div 5 (by decide) (by decide)) (div 7 (by decide) (by decide))
      exact Nat.Coprime.mul_right (co (by decide)) (co (by decide))
    exact Nat.Coprime.mul_right (co (by decide)) (Nat.Coprime.mul_right (co (by decide)) (co (by decide)))
  apply Nat.lt_of_mul_lt_mul_left (a:=210)
  calc
    210 * n^3 < n * n^3 := Nat.mul_lt_mul_of_pos_right hn (pow_pos (by omega) _)
    _ = n * (n * (n * n)) := by ring
    _ ≤ 2 * f 2 * (3 * f 3 * (5 * f 5 * (7 * f 7))) :=
      Nat.mul_le_mul (le _ (by decide)) (Nat.mul_le_mul (le _ (by decide))
        (Nat.mul_le_mul (le _ (by decide)) (le _ (by decide))))
    _ = 210 * (f 2 * (f 3 * (f 5 * f 7))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero (lowN_ne _ _)) product)

theorem window_ceiling (dp : 10 ≤ D) (hn : 2^(D^1000) ≤ n) : 2^(D^200) ≤ n :=
  (Nat.le_self_pow (show D ≠ 0 by omega) _).trans
    ((Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < 2) D)).trans (height_sieve dp hn))

theorem ready : ∀ᶠ D : ℕ in atTop, ∀ n : ℕ, 2^(D^1000) ≤ n →
    ∀ M : Scope, Zone D M → Ready n M := by
  obtain ⟨a₀,h⟩ := eventually_atTop.1 (Dl.band_gain 2)
  filter_upwards [eventually_ge_atTop (max 211 a₀),many_early] with D dp enough
  intro n hn M hm
  have large : 211 ≤ D := (le_max_left ..).trans dp
  have dp' : 10 ≤ D := by omega
  have low : 211 ≤ 2^(D^2) := large.trans
    ((Nat.le_self_pow (by decide : 2 ≠ 0) D).trans Nat.lt_two_pow_self.le)
  have high : 2^(D^2) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.pow_le_pow_right (show 0 < D by omega) (by decide : 2 ≤ 200))).trans
        (window_ceiling dp' hn)
  refine ⟨le_trans (by decide : 1 ≤ 211) (low.trans high),?_,lower_large (low.trans high)
    (fun p hp => lt_of_le_of_lt (by omega : 7 ≤ 2^(D^2)) (hm p hp).2.1)⟩
  intro p pn
  rcases le_or_gt p (2^(D^2)) with u|u
  · exact small_options hm u pn
  refine (Nat.sub_le p 1).trans ?_
  rcases le_or_gt p (2^(D^220)) with l|l
  · exact middle_options dp' hn hm enough u l pn
  exact later_options dp' hm (fun a ha => h a (((le_max_right ..).trans dp).trans
    ((Nat.le_self_pow (by decide : 210 ≠ 0) D).trans ha))) l pn

def tag (n : ℕ) (M : Scope) (p i : ℕ) :=
  if h : i < (options n M p).card then (options n M p).orderEmbOfFin rfl ⟨i,h⟩ else 1

variable {i j : ℕ}
theorem Ready.tagged (r : Ready n M) (pn : p ≤ n) (hi : i+1 < p) :
    tag n M p i ∈ options n M p := by
  have l := r.room p pn
  have t : i < (options n M p).card := by omega
  rw [tag,dite_eq_left t]
  exact (options n M p).orderEmbOfFin_mem rfl _

theorem Ready.distinct (r : Ready n M) (pn : p ≤ n) (hi : i+1 < p) (hj : j+1 < p)
    (e : tag n M p i = tag n M p j) : i = j := by
  have l := r.room p pn
  have t : i < (options n M p).card := by omega
  have u : j < (options n M p).card := by omega
  rw [tag,tag,dite_eq_left t,dite_eq_left u] at e
  exact congrArg Fin.val (((options n M p).orderEmbOfFin rfl).injective e)

end
end Erdos1189.Dense.Kl
