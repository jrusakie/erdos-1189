import Erdos1189.Shapes
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace Erdos1189.Box.Group
open Finset
open scoped Classical
noncomputable section

variable {J I K L : Type}
  [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]
  [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]

def base (g : Group J I) := g.p - Fintype.card J +
  (∑ j, (g.q j - (Fintype.card I + 1))) + Fintype.card J + ∑ i, g.u i

def weight (g : Group J I) := ∑ i, g.d i

theorem census {g : Group J I} (le : ∀ i, g.d i ≤ g.u i) :
    total g.plan + g.weight = g.base := by
  have hh : ∑ i, (g.u i - g.d i) + ∑ i, g.d i = ∑ i, g.u i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (le i)
  simp only [total,plan,Fintype.sum_option,Fintype.sum_sum_type,weight,base]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,Nat.cast_id]
  omega

theorem product_total (g : Group J I) (h : Group K L) :
    total (g.product h) = total g.plan + total h.plan + g.weight * h.weight := by
  simp only [total,product,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    weight,sum_mul_sum,add_assoc]
  rw [Fintype.sum_prod_type]

abbrev Full (J I K L : Type) := Nodes J I K L ⊕ Bool
abbrev Roles (J I K L : Type) := Rows J I K L ⊕ Option Bool

def adjusted (g : Group J I) (h : Group K L) (p q δ : ℕ) :
    Plan (Full J I K L) (Roles J I K L) :=
  graft (g.product h) (rect p q (δ+1)) (.inl none)

theorem adjusted_total {g : Group J I} {h : Group K L} {p q δ x y R b : ℕ}
    (co : g.Compatible h R b) (p2 : 2 ≤ p) (ql : δ < q)
    (gx : g.weight = x+1) (hy : h.weight = y+1) :
    total (g.adjusted h p q δ) + 3 = g.base + h.base + p + q + x*y + δ := by
  have pos : 0 < (g.product h).quota (.inl none) := Nat.sub_pos_of_lt co.a.parent
  have hg := graft_total (g.product h) (rect p q (δ+1)) _ pos
  rw [product_total,gx,hy,show (x+1)*(y+1)=x*y+x+y+1 by ring] at hg
  have hr := rect_total (e:=δ+1) p2 ql
  have ga := census (g:=g) (fun i => by have := co.a.room i; omega)
  have hc := census (g:=h) (fun i => by have := co.c.room i; omega)
  unfold adjusted
  omega

theorem adjusted_critical [Nonempty J] [Nonempty I] [Nonempty K] [Nonempty L]
    {g : Group J I} {h : Group K L} {p q δ R b : ℕ}
    (co : g.Compatible h R b) (p2 : 2 ≤ p) (ql : δ < q) :
    Critical (g.adjusted h p q δ) := by
  exact graft_critical (product_critical co)
    (rect_critical p2 (Nat.succ_pos _) ql) (Nat.sub_pos_of_lt co.a.parent)
    ⟨none,Nat.mul_pos (by decide : 0 < 2) (Nat.succ_pos _)⟩

theorem adjusted_separated (g : Group J I) (h : Group K L) (p q δ : ℕ) :
    Separated (g.adjusted h p q δ) :=
  graft_separated _ (product_separated _ _) (rect_separated ..)

end
end Erdos1189.Box.Group
