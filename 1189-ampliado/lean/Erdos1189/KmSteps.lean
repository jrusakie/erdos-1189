import Erdos1189.KmBand
import Erdos1189.KmWindow

/-! Bracket the cardinality by two successive floors. The logarithm of
the upper floor is bounded by an exponential in the accuracy index. -/
namespace Erdos1189.Dense.Km
open Finset Filter Real Topology
open scoped Classical
noncomputable section

def start (u : ℕ) := (floorN u)^(600*D u)

variable {u k : ℕ}

theorem D_exp (u : ℕ) : 2^u ≤ D u := by
  calc
    _ ≤ 2^(s u) := Nat.pow_le_pow_right (by decide) (by unfold s; omega)
    _ ≤ B u := Nat.pow_le_pow_left (by decide) _
    _ ≤ D u := Nat.le_mul_of_pos_left _ (by positivity)

theorem D_pos (u : ℕ) : 0 < D u := lt_of_lt_of_le (by positivity) (D_exp u)

theorem start_ge (u : ℕ) : floorN u ≤ start u :=
  Nat.le_self_pow (by have := D_pos u; omega : 600*D u ≠ 0) _

theorem start_grows (u : ℕ) : u ≤ start u := by
  have t {j : ℕ} (hj : 0 < j) : u ≤ 2^(D u^j) :=
    Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) ((D_exp u).trans (Nat.le_self_pow hj.ne' _)
        |>.trans' Nat.lt_two_pow_self.le))
  exact (t (by decide : 0 < 1000)).trans (start_ge u)

theorem bracket (U : ℕ) (h : start U ≤ k) :
    ∃ u ≥ U, start u ≤ k ∧ k < start (u+1) := by
  have p : ∃ a : ℕ, k < start (U+a) :=
    ⟨k+1,lt_of_lt_of_le (by omega) (start_grows _)⟩
  have v := Nat.find_spec p
  have z : Nat.find p ≠ 0 := by
    intro e
    rw [e,Nat.add_zero] at v
    exact h.not_gt v
  have t := not_lt.mp (Nat.find_min p (show Nat.find p - 1 < Nat.find p by omega))
  refine ⟨U+(Nat.find p - 1),by omega,t,?_⟩
  rwa [show U+(Nat.find p - 1)+1 = U+Nat.find p by omega]

theorem D_upper (u : ℕ) : D u ≤ 2^(10*(1000*u)) := by
  rw [D,B,←mul_pow,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

private theorem index_bound (hu : 1 ≤ u) (j : ℕ) :
    600*D (u+1) * (D (u+1))^j ≤ 2^((10+2*10*1000*(j+1))*u) := by
  have a : 600 ≤ 2^(10*u) :=
    (by decide : 600 ≤ (2:ℕ)^10).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have b : D (u+1) ≤ 2^((2*10*1000)*u) :=
    (D_upper _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [mul_assoc,←pow_succ']
  refine (Nat.mul_le_mul a (Nat.pow_le_pow_left b (j+1))).trans_eq ?_
  rw [←pow_mul,←pow_add]
  congr 1
  ring

private theorem floor_log (u j : ℕ) :
    log (((2^(D u^j))^(600*D u):ℕ):ℝ) ≤ ((600*D u * D u^j:ℕ):ℝ) := by
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,log_pow,log_pow,Nat.cast_mul (600*D u) (D u^j)]
  rw [←mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (by linarith only [GridMass.log_two_small])

theorem log_upper : ∃ C : ℕ, 0 < C ∧ ∀ u k : ℕ, 1 ≤ u → 0 < k → k < start (u+1) →
    log k ≤ (2:ℝ)^(C*u) := by
  refine ⟨10+2*10*1000*(1000+1),by positivity,?_⟩
  intro u k hu hk z
  have p := log_le_log (by positivity : 0 < (k:ℝ)) (Nat.cast_le.mpr z.le)
  exact p.trans ((floor_log (u+1) 1000).trans (by exact_mod_cast index_bound hu 1000))

theorem log_lower (hd : 100000 ≤ D u) (h : start u ≤ k) : (2:ℝ)^u ≤ log k := by
  have t : Large (D u) k := ⟨hd,(start_ge u).trans h⟩
  have b : (2:ℝ)^u ≤ (D u:ℝ)^4 := by
    exact_mod_cast (D_exp u).trans (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _)
  exact b.trans ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 20000)).trans t.log_bound)

end
end Erdos1189.Dense.Km
