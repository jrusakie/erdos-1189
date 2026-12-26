import Erdos1189.LargeDigits
/-! One fixed constant for all prime and efficiency estimates. No
uniformity in variable asymptotic constants is needed. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Filter Topology Erdos1189BBMST
open Count1189 (X Y scales Xtop)
variable {p t s k n j i : ℕ} {a b d q c : ℝ}
open Real 
variable {B C h r : ℕ} {K : ℝ} {f : ℕ → ℕ}

def benchmark (k : ℕ) := radius k * (1 + 1 / log k ^ 3)
def arity (k : ℕ) := ⌈10*log k⌉₊
def thin (k : ℕ) := ⌈sqrt k / log k ^ 5⌉₊
def broad (k : ℕ) := ⌈10*sqrt k⌉₊
def weightCut (k : ℕ) := ⌊(k:ℝ) / log k ^ 12⌋₊
def regularTax (k : ℕ) := 100 * slow k
def specialTax (k : ℕ) := 100 * log k ^ 2
def allowanceE (k : ℕ) := (k:ℝ) * (slow k)^2 / sqrt (log k)

structure Window (K : ℝ) (k : ℕ) : Prop where
  range : 5 ≤ k
  long : 100 ≤ log k
  prime : BandLimit K
  fixed : K ≤ sqrt (log k)
  room : log k ^ 40 ≤ sqrt k
  top : radius k ≤ K * X k / 2

theorem window_eventually : ∃ K, ∀ᶠ k : ℕ in atTop, Window K k := by
  obtain ⟨C,y,c⟩ := global_band
  let K := max C (2*(root+1))
  have g : BandLimit K := ⟨y.trans (le_max_left _ _),fun x h =>
    (c x h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h.le)⟩
  have t := Real.isLittleO_pow_log_id_atTop (n:=80) |>.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have e : root < K/2 := by
    have q : 2*(root+1) ≤ K := le_max_right _ _
    linarith
  refine ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop 5,logtop.eventually (eventually_ge_atTop 100),
    logtop.eventually (eventually_ge_atTop (K^2)),t.eventually (gt_mem_nhds zero_lt_one),
    radius_limit.eventually (gt_mem_nhds e),Xtop.eventually (eventually_gt_atTop 0)]
    with k p l v h q x
  refine ⟨p,l,g,le_sqrt_of_sq_le v,?_,?_⟩
  · have u := (div_lt_iff₀ (show (0:ℝ) < k by exact_mod_cast (show 0<k by omega))).mp h
    apply le_sqrt_of_sq_le
    rw [←pow_mul]
    exact u.le.trans (one_mul _).le
  · have u := (div_lt_iff₀ x).mp q
    linarith

variable (z : Window K k)
include z

theorem Window.lp : 0 < log k := by linarith [z.long]
theorem Window.l1 : 1 ≤ log k := by linarith [z.long]
theorem Window.pos : 0 < k := lt_of_lt_of_le (by decide) z.range
theorem Window.yp : 0 < sqrt k := sqrt_pos.mpr (Nat.cast_pos.mpr z.pos)
theorem Window.y1 : 1 ≤ sqrt k := one_le_sqrt.mpr (by exact_mod_cast z.pos)
theorem Window.zp : 0 < sqrt (log k) := sqrt_pos.mpr z.lp
theorem Window.z1 : 1 ≤ sqrt (log k) := one_le_sqrt.mpr z.l1
theorem Window.xp : 0 < X k := (scales (by exact_mod_cast (show 1<k from lt_of_lt_of_le (by decide) z.range))).1

omit z in
theorem rootX (k : ℕ) : X k = sqrt k * sqrt (log k) := sqrt_mul (Nat.cast_nonneg _) _

theorem Window.fits {n : ℕ} (u : n ≤ 40) : log k ^ n ≤ sqrt k :=
  (pow_le_pow_right₀ z.l1 u).trans z.room

theorem Window.flat : sqrt (log k) ≤ log k :=
  (le_mul_of_one_le_left z.zp.le z.z1).trans_eq ((sq _).symm.trans (sq_sqrt z.lp.le))

theorem Window.next : radius k < benchmark k :=
  lt_mul_of_one_lt_right (radius_pos z.pos) (lt_add_of_pos_right _ (by have := z.lp; positivity))

theorem Window.dp : 0 < benchmark k := (radius_pos z.pos).trans z.next

theorem Window.limit : benchmark k ≤ K * X k := by
  have h : 1 / log k ^ 3 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ z.l1) (by have := z.lp; positivity)
  have f := mul_le_mul_of_nonneg_left h (radius_pos z.pos).le
  unfold benchmark
  linarith only [f,z.top]

theorem Window.limit' : benchmark k ≤ sqrt k * log k := by
  have t := z.limit
  rw [rootX,mul_left_comm] at t
  exact t.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right z.fixed
    z.zp.le).trans_eq ((sq _).symm.trans (sq_sqrt z.lp.le))) z.yp.le)

theorem Window.dk : benchmark k ≤ k := by
  have u := z.fits (n:=1) (by decide)
  rw [pow_one] at u
  exact z.limit'.trans ((mul_le_mul_of_nonneg_left u z.yp.le).trans_eq
    ((sq _).symm.trans (sq_sqrt (Nat.cast_nonneg _))))

end
end Erdos1189.Refined
