import Erdos1189.WUpper
import Erdos1189.Reindex
/-! An item (p,t) adds the (t+1)-st digit for a prime p. The catalogue
only needs to handle k units of capacity. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Erdos1189BBMST
variable {p t s k n j i : ℕ} {a b d : ℝ}

abbrev Item := ℕ × ℕ
abbrev Stream := ℕ → Item

def fee (i : Item) := i.1 - 1
def weight (i : Item) : ℝ := fee i
def worth (i : Item) := tauTerm i.2
def speed (i : Item) := worth i / weight i
def tags (k : ℕ) := ((Icc 2 (k+1)).filter Nat.Prime) ×ˢ range k
def bill (f : Stream) (n : ℕ) := ∑ i ∈ range n, fee (f i)
def portfolio (f : Stream) (n : ℕ) := (range n).image f
def stock (f : Stream) (n : ℕ) := ∑ i ∈ range n, worth (f i)

theorem weight_nonneg (i : Item) : 0 ≤ weight i := Nat.cast_nonneg _

theorem weight_pos {i : Item} (h : i.1.Prime) : 0 < weight i := by
  exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt h.one_lt)

theorem speed_pos {i : Item} (h : i.1.Prime) : 0 < speed i :=
  div_pos (tauTerm_pos _) (weight_pos h)

theorem worth_eq {i : Item} (h : i.1.Prime) : worth i = weight i * speed i :=
  (mul_div_cancel₀ _ (weight_pos h).ne').symm

theorem mem_tags {i : Item} :
    i ∈ tags k ↔ i.1.Prime ∧ fee i ≤ k ∧ i.2 < k := by
  simp only [tags,mem_product,mem_filter,mem_Icc,mem_range,fee]
  constructor
  · rintro ⟨⟨⟨u,l⟩,h⟩,t⟩
    exact ⟨h,by omega,t⟩
  · rintro ⟨h,u,t⟩
    exact ⟨⟨⟨h.two_le,by omega⟩,h⟩,t⟩

theorem step_bill (f : Stream) (n : ℕ) : bill f (n+1) = bill f n + fee (f n) :=
  sum_range_succ _ _

theorem step_stock (f : Stream) (n : ℕ) : stock f (n+1) = stock f n + worth (f n) :=
  sum_range_succ _ _

theorem income_weight (f : Stream) (n : ℕ) : income n (weight ∘ f) = bill f n := by
  simp only [income,weight,Function.comp_apply,bill,Nat.cast_sum]

theorem total_weight {f : Stream} (h : Set.InjOn f (↑(range n))) :
    ∑ i ∈ portfolio f n, weight i = (bill f n : ℝ) := by
  rw [portfolio,sum_image h,←income_weight]
  rfl

theorem tau_lower (t : ℕ) : 1 / ((t:ℝ)+2) ≤ tauTerm t := by
  have v := Real.log_le_sub_one_of_pos (show 0 < ((t:ℝ)+1)/(t+2) by positivity)
  have f : ((t:ℝ)+1)/(t+2)-1 = -(1/(t+2)) := by field_simp; ring
  rw [f,Real.log_div (by positivity) (by positivity)] at v
  unfold tauTerm
  rw [Real.log_div (by positivity) (by positivity)]
  linarith

theorem tau_strict (h : s < t) : tauTerm t < tauTerm s := by
  unfold tauTerm
  apply Real.log_lt_log (by positivity)
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have u : (s:ℝ) < t := by exact_mod_cast h
  nlinarith

theorem worth_le (i : Item) : worth i ≤ 1 :=
  (tauTerm_le_inv _).trans ((div_le_iff₀ (by positivity)).mpr (by simp))

theorem tau_mul_le (t : ℕ) : tauTerm t * ((t:ℝ)+1) ≤ 1 :=
  (le_div_iff₀ (by positivity)).mp (tauTerm_le_inv t)

theorem high_exp {i : Item} (h : i.1.Prime) (q : 0 < d) :
    1 / d ≤ speed i ↔ weight i ≤ d * worth i := by
  rw [speed,div_le_div_iff₀ q (weight_pos h),one_mul,mul_comm (worth i)]

theorem high_strict {i : Item} (h : i.1.Prime) (q : 0 < d) :
    1 / d < speed i ↔ weight i < d * worth i := by
  rw [speed,div_lt_div_iff₀ q (weight_pos h),one_mul,mul_comm (worth i)]

theorem unit_budget {i : Item} (h : weight i ≤ d * worth i) (g : 0 ≤ d) :
    weight i * ((i.2:ℝ)+1) ≤ d := by
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (i.2:ℝ)+1)).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_right g (tau_mul_le _)

end
end Erdos1189.Refined
