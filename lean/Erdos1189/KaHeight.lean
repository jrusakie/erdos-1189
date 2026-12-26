import Erdos1189.KaJoin
import Erdos1189.KlFinish
import Erdos1189.KmTransfer

/-! Composition at the chosen floor for each accuracy index.
The only remaining finite input here is the selector theorem. -/
namespace Erdos1189.Dense.Ka
open Finset Filter Dc Kc
open scoped Classical
noncomputable section

variable {n D k : ℕ} {V : Pattern} {F : ℕ → Scope} {m : ℕ → ℕ} {ε : ℝ} {M R : Scope}

theorem fit (h : Km.Large D n) (u : Km.Supply n D (D^3) V F m ε)
    (z : Kl.Input D n V.card M R) (tiny : ε < 1 / 100000000)
    (critical : ∀ t a, Kc.Sound t a → Critical (a.plan t))
    (lo : (1-Real.log 2 - 2*ε)*((n^(600*D) : ℕ):ℝ) ≤ k)
    (hi : (k:ℝ) ≤ (1-Real.log 2 - ε)*((n^(600*D) : ℕ):ℝ)) :
    ∃ A, IsIrreducibleCoveringSet A ∧ A.card = k ∧ ∀ x ∈ A, x ≤ n^(600*D) := by
  obtain ⟨B,hb⟩ := h.digits
  obtain ⟨L,Z,hl,hz,w⟩ := h.registers
  obtain ⟨G,A,ag⟩ := h.types u.few
  obtain ⟨s,a⟩ := join h u z hb hl hz w ag
  let r := Rig.mk (regLayout n D V F M R B L Z) m B G A
  have window : r.Window ε :=
    ⟨u.window.lower,u.window.upper,u.window.pairs,u.window.tiny,u.window.room,u.window.overhead⟩
  have e : r.z.M = M := registers_eq
  have tags : Reserve r.z.n r.z.M r.z.height := by rw [e]; exact z.reserve
  have low : Kl.Lower r.z.n r.z.M := by rw [e]; exact z.lower
  exact a.realize window tiny lo hi tags low critical

theorem reaches (critical : ∀ t a, Kc.Sound t a → Critical (a.plan t)) : Km.Reaches := by
  obtain ⟨d,hd⟩ := eventually_atTop.1 Kl.inputs
  filter_upwards [Km.supply,Km.D_large,eventually_ge_atTop d,
    eventually_ge_atTop 100000000] with u hu ge e t
  intro n hn k l v
  obtain ⟨V,F,m,s⟩ := hu n hn
  have le : d ≤ Km.D u := e.trans (Nat.lt_two_pow_self.le.trans (Km.D_exp u))
  obtain ⟨M,R,z⟩ := hd _ le n hn V.card s.several s.few
  have tiny : Km.eps u < 1/100000000 := by
    refine one_div_lt_one_div_of_lt (by norm_num) ?_
    exact_mod_cast t.trans_lt Nat.lt_two_pow_self
  exact fit ⟨ge,hn⟩ s z tiny critical l v

end
end Erdos1189.Dense.Ka
