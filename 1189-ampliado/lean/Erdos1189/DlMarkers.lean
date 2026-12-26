import Erdos1189.DlSplit

/-! A fixed choice of markers works for every sufficiently long
interval and every sufficiently large lower cutoff, independently. -/
namespace Erdos1189.Dense
open Finset Filter
open scoped Classical
noncomputable section

namespace Dl
variable {K n l H : ℕ} {f : ℕ → Scope} {ε : ℝ}

theorem count_good (hk : K ≤ n) (hl : 1 ≤ l) (hm : Clear K (markers l f))
    (small : ((misses (Short K n) H).card : ℝ) ≤ ε/3 * H)
    (large : ((misses (Thin K) H).card : ℝ) ≤ ε/3 * H)
    (seen : ((misses (fun t : ℕ => Reads l f t.primeFactors) H).card : ℝ) ≤ ε/3 * H) :
    (1-ε)*(H:ℝ) ≤ (((Icc 1 H).filter (dlGood n l f)).card : ℝ) := by
  let A := misses (Short K n) H
  let B := misses (Thin K) H
  let C := misses (fun t : ℕ => Reads l f t.primeFactors) H
  let G := (Icc 1 H).filter (dlGood n l f)
  have incl : Icc 1 H ⊆ G ∪ (A ∪ (B ∪ C)) := by
    intro t ht
    obtain ⟨pt,le⟩ := mem_Icc.mp ht
    by_cases a : Short K n t
    · by_cases b : Thin K t
      · by_cases r : Reads l f t.primeFactors
        · exact mem_union_left _ (mem_filter.mpr ⟨ht,good_split hk hl hm pt a b r⟩)
        exact mem_union_right _ (mem_union_right _ (mem_union_right _
          (mem_misses.mpr ⟨⟨pt,le⟩,r⟩)))
      exact mem_union_right _ (mem_union_right _ (mem_union_left _
        (mem_misses.mpr ⟨⟨pt,le⟩,b⟩)))
    exact mem_union_right _ (mem_union_left _ (mem_misses.mpr ⟨⟨pt,le⟩,a⟩))
  have card : H ≤ G.card + (A.card + (B.card + C.card)) := by
    have le := card_le_card incl
    rw [Nat.card_Icc,Nat.add_sub_cancel] at le
    exact le.trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _))
  have h : (H:ℝ) ≤ G.card + ((A.card:ℝ) + (B.card + (C.card:ℝ))) := by exact_mod_cast card
  change (1-ε)*(H:ℝ) ≤ G.card
  change (A.card:ℝ) ≤ _ at small
  change (B.card:ℝ) ≤ _ at large
  change (C.card:ℝ) ≤ _ at seen
  linarith

end Dl

theorem uniform_markers {l : ℕ} (hl : 1 ≤ l) {ε : ℝ} (he : 0 < ε) :
    ∃ f : ℕ → Scope, Markers l f ∧ (∀ p ∈ markers l f, Nat.Prime p) ∧ 2 ∉ markers l f ∧
      ∃ L : ℕ, ∀ n : ℕ, L ≤ n → ∀ H : ℕ, L ≤ H →
        (1-ε)*(H:ℝ) ≤ (((Icc 1 H).filter (dlGood n l f)).card : ℝ) := by
  have e : 0 < ε/3 := by positivity
  obtain ⟨K,hK,large⟩ := Dl.square_bound e
  obtain ⟨f,hm,hf,seen⟩ := Dl.cycles K l e
  obtain ⟨L,sl⟩ := eventually_atTop.1 (Dl.short_bound K e)
  obtain ⟨J,sj⟩ := eventually_atTop.1 seen
  refine ⟨f,hm,fun p hp => (hf p hp).1,fun h => (hf 2 h).2.not_ge hK,
    max K (max L J),?_⟩
  intro n hn H hH
  exact Dl.count_good ((le_max_left ..).trans hn) hl hf
    (sl n (by omega) H) (large H) (sj H (by omega))

theorem dense_markers {l : ℕ} (hl : 1 ≤ l) {ε : ℝ} (he : 0 < ε) :
    ∃ f : ℕ → Scope, Markers l f ∧ (∀ p ∈ markers l f, Nat.Prime p) ∧ 2 ∉ markers l f ∧
      ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, n^50 ≤ H →
        (1-ε)*(H:ℝ) ≤ (((Icc 1 H).filter (dlGood n l f)).card : ℝ) := by
  obtain ⟨f,hm,hp,two,L,h⟩ := uniform_markers hl he
  refine ⟨f,hm,hp,two,?_⟩
  filter_upwards [eventually_ge_atTop L] with n hn
  exact fun H hH => h n hn H (hn.trans ((Nat.le_self_pow (by decide : 50 ≠ 0) n).trans hH))

end
end Erdos1189.Dense
