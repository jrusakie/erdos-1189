import Erdos1189.DmDeck

namespace Erdos1189.Dense.GridMass
open Finset Filter Real Topology
open scoped Classical
noncomputable section

variable {a b d i j k m n p q x B D K : ℕ} {u v w : BandSet}

/-! Each smooth row either realizes a candidate, has a forbidden hit
or a close pair, or incurs a cardinality or missing-mass charge. -/

def warnings (B D : ℕ) :=
  (grid B D).filter (fun i => i < 300*D ∧ ¬Allowed D i)

def nextTo (K i : ℕ) := Ico (i+1) (i+gap K)
def rate (D K : ℕ) := (2:ℝ)^K / edge D

def toll (B D K n a : ℕ) :=
  (∑ v ∈ deck B D, coin (Hits n a v)) +
  (∑ i ∈ warnings B D, coin (Hit n a i)) +
  (∑ i ∈ grid B D, ∑ j ∈ nextTo K i, coin (Hits n a {i,j})) +
  coin (K < (occupied (grid B D) n a).card) +
  rate D K * ((edge D:ℝ) - score (occupied (grid B D) n a))

theorem rate_nn (D K : ℕ) : 0 ≤ rate D K := by unfold rate; positivity

theorem rate_applies (h : (edge D:ℝ) ≤ (2:ℝ)^K * ((edge D:ℝ) - score v)) :
    1 ≤ rate D K * ((edge D:ℝ) - score v) := by
  have t : 0 < (edge D:ℝ) := by unfold edge; positivity
  rw [rate,div_mul_eq_mul_div,one_le_div t]
  exact h

theorem coin_sum {ι : Type} {s : Finset ι} {y : ι} {P : ι → Prop}
    (m : y ∈ s) (h : P y) : 1 ≤ ∑ j ∈ s, coin (P j) :=
  (coin_yes h).ge.trans (single_le_sum (f:=fun i => coin (P i)) (fun _ _ => coin_nn _) m)

theorem close_charge (e : ¬ Far K (occupied (grid B D) n a)) :
    1 ≤ ∑ i ∈ grid B D, ∑ j ∈ nextTo K i, coin (Hits n a {i,j}) := by
  unfold Far at e
  push Not at e
  obtain ⟨i,u,j,m,t,g⟩ := e
  obtain ⟨b,w⟩ := occupied_iff.mp u
  have y : Hits n a {i,j} := by
    intro l r
    rcases mem_insert.mp r with rfl|r
    · exact w
    rw [mem_singleton.mp r]
    exact (occupied_iff.mp m).2
  refine le_trans ?_ (single_le_sum (f:=fun i => ∑ j ∈ nextTo K i, coin (Hits n a {i,j}))
    (fun _ _ => sum_nonneg fun _ _ => coin_nn _) b)
  exact coin_sum (P:=fun j => Hits n a {i,j}) (mem_Ico.mpr ⟨t,g⟩) y

theorem charge_row (B D K : ℕ) (t : 1 < n) (u : a ∈ Icc 1 (n^(600*D))) :
    coin (∀ p : ℕ, Nat.Prime p → p ∣ a → p^2 ≤ n^(600*D)) ≤ toll B D K n a := by
  let G := grid B D
  let v := occupied G n a
  have p : 0 ≤ ∑ w ∈ deck B D, coin (Hits n a w) := sum_nonneg fun _ _ => coin_nn _
  have q : 0 ≤ ∑ i ∈ warnings B D, coin (Hit n a i) := sum_nonneg fun _ _ => coin_nn _
  have r : 0 ≤ ∑ i ∈ G, ∑ j ∈ nextTo K i, coin (Hits n a {i,j}) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => coin_nn _
  have s := coin_nn (K < v.card)
  have f : score v ≤ edge D := (score_bound t u G).trans (Nat.le_add_right _ _)
  have z := mul_nonneg (rate_nn D K) (sub_nonneg.mpr (Nat.cast_le.mpr f : (score v:ℝ) ≤ edge D))
  change _ ≤ (∑ w ∈ deck B D, coin (Hits n a w)) + (∑ i ∈ warnings B D, coin (Hit n a i)) +
    (∑ i ∈ G, ∑ j ∈ nextTo K i, coin (Hits n a {i,j})) + coin (K < v.card) +
    rate D K * ((edge D:ℝ) - score v)
  by_cases h : ∀ p : ℕ, Nat.Prime p → p ∣ a → p^2 ≤ n^(600*D)
  swap
  · rw [coin_no h]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg p q) r) s) z
  rw [coin_yes h]
  by_cases e : K < v.card
  · linarith only [p,q,r,coin_yes e,z]
  by_cases l : ∀ i ∈ v, Allowed D i
  swap
  · push Not at l
    obtain ⟨i,m,b⟩ := l
    have y : i ∈ warnings B D := mem_filter.mpr ⟨(occupied_iff.mp m).1,
      occupied_lt (mem_filter.mpr ⟨u,h⟩) t m,b⟩
    have a1 := coin_sum (P:=Hit n a) y (occupied_iff.mp m).2
    linarith only [p,a1,r,s,z]
  by_cases d : Far K v
  swap
  · have j : 1 ≤ ∑ i ∈ G, ∑ j ∈ nextTo K i, coin (Hits n a {i,j}) := close_charge d
    linarith only [p,q,j,s,z]
  rcases deck_dichotomy (occupied_sub G n a) l d (le_of_not_gt e) with ⟨w,m,b⟩|o
  · have a1 := coin_sum (P:=Hits n a) m (fun _ k => occupied_hits G n a _ (b k))
    linarith only [a1,q,r,s,z]
  · linarith only [p,q,r,s,rate_applies o]

end
end Erdos1189.Dense.GridMass
