import Erdos1189.KaTerminal

namespace Erdos1189.Dense
open Finset Filter Dc Ka
open scoped Classical
noncomputable section

variable {n D H : ℕ} {M : Scope} {W : Stock} {A : Goods}

theorem Ka.unshield (h : Fits n (shelf n D M) (lowN n M) H A) (d : 0 < D) :
    Fits n M (lowN n M) H A := by
  refine ⟨h.1,fun e he => ?_⟩
  obtain ⟨⟨ne,u⟩,o⟩ := h.2 _ he
  refine ⟨⟨ne,fun p hp => ?_⟩,o⟩
  obtain ⟨pr,l⟩ := u p hp
  refine ⟨pr,l.elim Or.inl ?_⟩
  intro m
  rcases mem_union.mp m with x|x
  · exact Or.inr x
  exact Or.inl ((Nat.le_self_pow (by omega : 200*D ≠ 0) n).trans_lt (mem_Ioc.mp x).1)

theorem Layout.Taken.merge {z : Layout} {d : Choice} (h : z.Taken d)
    (ok : Affordable z.n (shelf z.n z.D z.M) z.height W)
    (stock : Reserve z.n z.M z.height) (read : ∃ S, z.n ≤ W.count S) :
    ∃ G : Goods, G.map Prod.fst = W + (z.allGoods d).map Prod.fst ∧
      Fits z.n z.M (lowN z.n z.M) z.height G ∧ ReadsLow (lowN z.n z.M) G := by
  have large : 0 < z.D := by have := h.ready.fields.good.large; omega
  have eq := shelf_low (n:=z.n) (M:=z.M) large
  have more : Reserve z.n (shelf z.n z.D z.M) z.height := by
    unfold Reserve
    rw [eq]
    exact stock
  obtain ⟨A,r,fit,l⟩ := ok.number h.ready.fields.pos more read
  rw [eq] at fit l
  obtain ⟨qa,ea⟩ := unshield fit large
  obtain ⟨qb,eb⟩ := h.real
  refine ⟨A+z.allGoods d,by rw [Multiset.map_add,r],⟨?_,?_⟩,?_⟩
  · rw [Multiset.map_add, Multiset.nodup_add]
    refine ⟨qa,qb,Multiset.disjoint_left.mpr ?_⟩
    intro m x y
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp x
    obtain ⟨b,hb,e⟩ := Multiset.mem_map.mp y
    obtain ⟨ua,_,ta,da,fa⟩ := ea _ ha
    obtain ⟨ub,_,tb,db,fb⟩ := eb _ hb
    have f := eq_scope ua ub (fa.symm.trans (e.symm.trans fb)) da db
    have ma : a.1 ∈ W := r ▸ Multiset.mem_map.mpr ⟨_,ha,rfl⟩
    have small := (ok _ ma).2.1
    rw [f] at small
    have := h.many hb
    omega
  · intro a ha
    exact (Multiset.mem_add.mp ha).elim (ea a) (eb a)
  · intro q hq j hj
    obtain ⟨a,ha,u⟩ := l q hq j hj
    exact ⟨a,Multiset.mem_add.mpr (Or.inl ha),u⟩

end
end Erdos1189.Dense
