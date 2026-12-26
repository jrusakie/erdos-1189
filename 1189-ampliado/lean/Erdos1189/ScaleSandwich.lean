import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
/-! Multiplicative annuli with just two limiting endpoints. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology
variable {F G : ℝ → ℕ → ℝ} {a b d e l u q c : ℝ}

def Between (F : ℝ → ℕ → ℝ) (a b : ℝ) := ∀ c : ℝ, 0 < c →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, a * c^2 - ε ≤ F c n ∧ F c n ≤ b * c^2 + ε

theorem Between.add (h : Between F a b) (j : Between G d e) :
    Between (fun c n => F c n + G c n) (a+d) (b+e) := by
  intro c v t p
  filter_upwards [h c v _ (half_pos p),j c v _ (half_pos p)] with n s r
  constructor <;> linarith [s.1,s.2,r.1,r.2]

theorem Between.scale (h : Between F a b) (p : 0 < q) :
    Between (fun c n => F (c*q) n) (a*q^2) (b*q^2) := by
  intro c v t e
  filter_upwards [h _ (mul_pos v p) _ e] with n s
  constructor <;> linarith [s.1,s.2]

theorem Between.limit {A B : ℕ → ℝ}
    (h : ∀ i, Between F (A i) (B i)) (l : Tendsto A atTop (𝓝 a)) (u : Tendsto B atTop (𝓝 b)) :
    Between F a b := by
  intro c v t p
  have x := (l.mul_const (c^2)).eventually (Ioi_mem_nhds (show a*c^2-t/2 < a*c^2 by linarith))
  have y := (u.mul_const (c^2)).eventually (Iio_mem_nhds (show b*c^2 < b*c^2+t/2 by linarith))
  obtain ⟨i,p1,p2⟩ := (x.and y).exists
  change a*c^2-t/2 < A i*c^2 at p1
  change B i*c^2 < b*c^2+t/2 at p2
  filter_upwards [h i c v _ (half_pos p)] with n s
  constructor <;> linarith [s.1,s.2]

theorem Between.result (h : Between F a a) (v : 0 < c) :
    Tendsto (F c) atTop (𝓝 (a*c^2)) := by
  apply tendsto_order.mpr
  constructor
  · intro l t
    filter_upwards [h c v _ (half_pos (sub_pos.mpr t))] with n s
    linarith [s.1]
  · intro u t
    filter_upwards [h c v _ (half_pos (sub_pos.mpr t))] with n s
    linarith [s.2]

theorem between_of_bounds (h : ∀ c : ℝ, 0 < c → ∃ f g : ℕ → ℝ,
    Tendsto f atTop (𝓝 (a*c^2)) ∧ Tendsto g atTop (𝓝 (b*c^2)) ∧
      ∀ᶠ n in atTop, f n ≤ F c n ∧ F c n ≤ g n) : Between F a b := by
  intro c v t p
  obtain ⟨f,g,x,y,s⟩ := h c v
  filter_upwards [x.eventually (Ioi_mem_nhds (show a*c^2-t < a*c^2 by linarith)),
    y.eventually (Iio_mem_nhds (show b*c^2 < b*c^2+t by linarith)),s] with n w z l
  exact ⟨le_trans (le_of_lt w) l.1,le_trans l.2 (le_of_lt z)⟩

end
end Erdos1189.Refined
