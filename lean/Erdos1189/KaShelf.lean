import Erdos1189.DaPair
import Erdos1189.KcData

/-! Including the gate interval among the protected coordinates is
harmless for the low period. It separates the new triple supports
from every terminal, which has two leaves outside the interval. -/
namespace Erdos1189.Dense.Ka
open Finset Filter Dc Kc
open scoped Classical
noncomputable section

def shelf (n D : ℕ) (M : Scope) : Scope :=
  M ∪ Ioc (n^(200*D)) (n^(200*D+1))

variable {n D p q r a b c e k : ℕ} {M S : Scope}

theorem shelf_low (hD : 0 < D) : lowN n (shelf n D M) = lowN n M := by
  suffices lowPool n (shelf n D M) = lowPool n M by rw [lowN,lowN,this]
  ext i
  rw [mem_lowPool,mem_lowPool]
  refine ⟨fun h => ⟨h.1,fun p hp => h.2 p (mem_union_left _ hp)⟩,?_⟩
  rintro ⟨l,u⟩
  refine ⟨l,?_⟩
  intro p hp pr dvd
  rcases mem_union.mp hp with x|x
  · exact u p x pr dvd
  exact (mem_Ioc.mp x).1.not_ge (((Nat.le_of_dvd l.1 dvd).trans l.2).trans
    (Nat.le_self_pow (by omega : 200*D ≠ 0) n))

def Point (n : ℕ) (M : Scope) (a p : ℕ) :=
  (Nat.Prime p ∧ (n < p ∨ p ∈ M)) ∧ p ≤ n^a

theorem point_site (h : Site n a p) : Point n M a p :=
  ⟨⟨h.1,Or.inl h.2.1⟩,h.2.2⟩

theorem point_mark (x : p ∈ M) (pr : p.Prime) (le : p ≤ n) : Point n M 1 p :=
  ⟨⟨pr,Or.inr x⟩,by simpa⟩

theorem Point.pair (hp : Point n M a p) (hq : Point n M b q) (hk : k ≤ n^c) :
    Pay n M c (a+b+c) (block {p,q} k) := by
  refine Pay.line ⟨⟨by simp,?_⟩,Or.inl card_le_two⟩ hk ?_
  · intro x hx
    rcases mem_insert.mp hx with rfl|e
    · exact hp.1
    · obtain rfl := mem_singleton.mp e
      exact hq.1
  · rw [pow_add,pow_add]
    exact Nat.mul_le_mul ((pair_volume hp.1.1.pos).trans (Nat.mul_le_mul hp.2 hq.2)) hk

theorem volume_cons (hp : 0 < p) (S : Scope) : volume (insert p S) ≤ p * volume S := by
  by_cases hm : p ∈ S
  · rw [insert_eq_of_mem hm]
    exact Nat.le_mul_of_pos_left _ hp
  · exact le_of_eq (prod_insert hm)

theorem Point.triple (hp : Point n M a p) (hq : Point n M b q) (hr : Point n M c r)
    (pm : p ∈ M) (qm : q ∈ M) (hk : k ≤ n^e) :
    Pay n M e (a+(b+c)+e) (block {p,q,r} k) := by
  have sm : ({p,q,r} : Scope) \ M ⊆ {r} := by
    intro x hx
    obtain ⟨xs,xm⟩ := mem_sdiff.mp hx
    rcases mem_insert.mp xs with rfl|y
    · exact absurd pm xm
    rcases mem_insert.mp y with rfl|y
    · exact absurd qm xm
    exact y
  refine Pay.line ⟨⟨by simp,?_⟩,Or.inr ((card_le_card sm).trans (card_singleton _).le)⟩ hk ?_
  · intro x hx
    rcases mem_insert.mp hx with rfl|e
    · exact hp.1
    rcases mem_insert.mp e with rfl|f
    · exact hq.1
    · obtain rfl := mem_singleton.mp f
      exact hr.1
  · rw [pow_add,pow_add,pow_add]
    refine Nat.mul_le_mul ((volume_cons hp.1.1.pos _).trans (Nat.mul_le_mul hp.2 ?_)) hk
    exact (pair_volume hq.1.1.pos).trans (Nat.mul_le_mul hq.2 hr.2)

end
end Erdos1189.Dense.Ka
