import Erdos1189.KlMass
import Erdos1189.KlForced

/-! Two disjoint intervals guarantee the two readings of the marker
batch. The estimates fit the integer rounding margin simultaneously. -/
namespace Erdos1189.Dense.Kl
open Finset Filter Real
open scoped Classical
noncomputable section

variable {S T M R : Scope} {n t p q H D s : ℕ}

def both (D : ℕ) := batch D 3 40 ∪ batch D 40 100

theorem missed_reads (inc : both D ⊆ M) (H : ℕ) :
    Dl.misses (fun t : ℕ => Reads 1 (fun _ => M) t.primeFactors) H ⊆
      avoiding (batch D 3 40) H ∪ avoiding (batch D 40 100) H := by
  intro t ht
  obtain ⟨⟨hp,hu⟩,no⟩ := Dl.mem_misses.mp ht
  by_cases a : ∀ p ∈ batch D 3 40, ¬p ∣ t
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hu⟩,a⟩)
  by_cases b : ∀ p ∈ batch D 40 100, ¬p ∣ t
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hu⟩,b⟩)
  push Not at a b
  obtain ⟨p,ap,tp⟩ := a
  obtain ⟨q,bq,tq⟩ := b
  obtain ⟨⟨_,u⟩,pp⟩ := mem_batch.mp ap
  obtain ⟨⟨l,_⟩,pq⟩ := mem_batch.mp bq
  have ne := (u.trans_lt l).ne
  have sub : ({p,q} : Scope) ⊆ t.primeFactors ∩ M := by
    apply insert_subset_iff.mpr
    exact ⟨mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,tp,hp.ne'⟩,inc (mem_union_left _ ap)⟩,
      singleton_subset_iff.mpr (mem_inter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨pq,tq,hp.ne'⟩,inc (mem_union_right _ bq)⟩)⟩
  apply (no ?_).elim
  intro i hi
  simpa [ne] using card_le_card sub

theorem reading_loss : ∀ᶠ D : ℕ in atTop, ∀ M : Scope, both D ⊆ M →
    ∀ H : ℕ, 2^(D^1000) ≤ H →
      ((Dl.misses (fun t : ℕ => Reads 1 (fun _ => M) t.primeFactors) H).card:ℝ)
        ≤ 4/(D:ℝ)^5 * H := by
  filter_upwards [batch_omit (a:=3) (b:=40) (by decide) (by decide),
    batch_omit (a:=40) (b:=100) (by decide) (by decide)] with D a b
  intro M inc H h
  have le := (card_le_card (missed_reads inc H)).trans (card_union_le _ _)
  refine (Nat.cast_le.mpr le).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add (a H h) (b H h)).trans_eq ?_
  ring

theorem loss_budget (dp : 10 ≤ D) :
    4/(D:ℝ)^5 ≤ 1/(4*((↑(2*D^3 : ℕ)):ℝ))/3 := by
  have h : (10:ℝ) ≤ D := by exact_mod_cast dp
  have pos : (0:ℝ) < D := by linarith
  push_cast
  field_simp
  nlinarith

theorem tags_supply : ∀ᶠ D : ℕ in atTop, ∀ n : ℕ, 2^(D^1000) ≤ n →
    ∀ M : Scope, Zone D M → both D ⊆ M → supplyTags 1 (fun _ => M) n (2*D^3) := by
  filter_upwards [reading_loss,poly_exp 1 10,eventually_ge_atTop 10] with D r h dp
  intro n hn M z inc H hH
  have pos : 0 < D := by omega
  have kp : 0 < D^5 := pow_pos pos _
  rw [one_mul] at h
  have cap : 2^D ≤ n :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2^(D^200) : ℕ)^D)).trans (height_sieve dp hn)
  have lim : D^5 ≤ 2^D := (Nat.pow_le_pow_right pos (by decide : 5 ≤ 10)).trans h
  have small : (D^5)^2 ≤ n := by rw [←pow_mul]; exact h.trans cap
  have clear : Dl.Clear (D^5) (markers 1 (fun _ => M)) := by
    intro p hp
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
    obtain ⟨prime,l,_⟩ := z _ h
    exact ⟨prime,(lim.trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_self_pow (by decide : 2 ≠ 0) D))).trans_lt l⟩
  have budget := loss_budget dp
  have base : 1/(↑(D^5:ℕ):ℝ) ≤ 4/(D:ℝ)^5 := by
    rw [Nat.cast_pow]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have bound := mul_le_mul_of_nonneg_right (base.trans budget) (Nat.cast_nonneg H)
  exact Dl.count_good (lim.trans cap) (by decide) clear
    ((short kp small H).trans bound) ((thin kp H).trans bound)
    ((r M inc H (hn.trans ((Nat.le_self_pow (by decide : 50 ≠ 0) n).trans hH))).trans
      (mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg H)))

end
end Erdos1189.Dense.Kl
