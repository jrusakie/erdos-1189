import Erdos1189.DaTerminal
import Erdos1189.DlTags
import Erdos1189.DlRealize

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

def Reserve (n : ℕ) (M : Scope) (H : ℕ) : Prop :=
  ∀ d : ℕ, d ≤ H →
      ∃ T : Scope, T.card = d ∧ (∀ t ∈ T, t ∣ lowN n M ∧ t ≤ n*d) ∧
        (n ≤ d → ∀ q : ℕ, Nat.Prime q → ∀ e : ℕ, q^e ∣ lowN n M → ∃ t ∈ T, q^e ∣ t)

def Affordable (n : ℕ) (M : Scope) (H : ℕ) (W : Stock) : Prop :=
  ∀ S ∈ W, Upper n M S ∧ (S.card ≤ 2 ∨ (S \ M).card ≤ 1) ∧
    volume S * (n * W.count S) ≤ H

def numbered (S T : Scope) : Goods := T.val.map fun a => (S,volume S * a)
theorem numbered_mem {S T : Scope} {r : Scope × ℕ} :
    r ∈ numbered S T ↔ ∃ a ∈ T, (S,volume S*a) = r := by simp [numbered]

theorem copy_stock (W : Stock) : (∑ S ∈ W.toFinset, block S (W.count S)) = W := by
  apply Multiset.ext.mpr
  intro S
  rw [rowsum_count]
  simp only [block,Multiset.count_replicate,sum_ite_eq',Multiset.mem_toFinset]
  split
  · rfl
  · exact (Multiset.count_eq_zero_of_notMem ‹_›).symm

theorem numbered_stock (W : Stock) (T : Scope → Scope) (e : ∀ S ∈ W, (T S).card = W.count S) :
    (∑ S ∈ W.toFinset, numbered S (T S)).map Prod.fst = W := by
  rw [rowsum_map]
  apply Eq.trans _ (copy_stock W)
  apply sum_congr rfl
  intro S hs
  rw [←e S (Multiset.mem_toFinset.mp hs)]
  simp [numbered,block,Multiset.map_map]

variable {n H : ℕ} {M : Scope} {W : Stock}

theorem Affordable.number (h : Affordable n M H W) (hn : 0 < n) (stock : Reserve n M H)
    (read : ∃ S, n ≤ W.count S) :
    ∃ G : Goods, G.map Prod.fst = W ∧ Fits n M (lowN n M) H G ∧ ReadsLow (lowN n M) G := by
  have bound (S : Scope) (hs : S ∈ W) : W.count S ≤ H :=
    (Nat.le_mul_of_pos_left _ hn).trans ((Nat.le_mul_of_pos_left _ (upper_volume
      (h _ hs).1)).trans (h _ hs).2.2)
  choose! T e u a using fun S hs => stock _ (bound S hs)
  let G := fun S => numbered S (T S)
  refine ⟨_,numbered_stock W T e,⟨rowsum_snd _ G ?_ ?_,?_⟩,?_⟩
  · intro S hs
    have pos := upper_volume (h _ (Multiset.mem_toFinset.mp hs)).1
    rw [show G S = numbered S (T S) from rfl,numbered,Multiset.map_map]
    exact (Multiset.nodup_map_iff_of_inj_on
      (fun _ _ _ _ q => Nat.eq_of_mul_eq_mul_left pos q)).mpr (T S).nodup
  · intro S hs U hu x hx y hy eq
    obtain ⟨t,ht,rfl⟩ := numbered_mem.mp hx
    obtain ⟨b,hb,rfl⟩ := numbered_mem.mp hy
    have s := Multiset.mem_toFinset.mp hs
    have v := Multiset.mem_toFinset.mp hu
    exact eq_scope (h _ s).1 (h _ v).1 eq (u S s _ ht).1 (u U v _ hb).1
  · intro r hr
    obtain ⟨S,hs,e⟩ := mem_rowsum.mp hr
    obtain ⟨t,ht,rfl⟩ := numbered_mem.mp e
    have s := Multiset.mem_toFinset.mp hs
    obtain ⟨d,l⟩ := u S s t ht
    exact ⟨(h _ s).1,(Nat.mul_le_mul_left _ l).trans (h _ s).2.2,t,d,rfl⟩
  · intro q hq j hj
    obtain ⟨S,hs⟩ := read
    have hm := Multiset.count_pos.mp (hn.trans_le hs)
    obtain ⟨t,ht,d⟩ := a S hm hs q hq j hj
    exact ⟨_,mem_rowsum.mpr ⟨_,Multiset.mem_toFinset.mpr hm,
      numbered_mem.mpr ⟨_,ht,rfl⟩⟩, dvd_mul_of_dvd_right d _⟩

theorem Layout.Applied.merge {z : Layout} {d : Choice} (h : z.Applied d)
    (ok : Affordable z.n z.M z.height W)
    (stock : Reserve z.n z.M z.height) (read : ∃ S, z.n ≤ W.count S) :
    ∃ G : Goods, G.map Prod.fst = W + (z.allGoods d).map Prod.fst ∧
      Fits z.n z.M (lowN z.n z.M) z.height G ∧ ReadsLow (lowN z.n z.M) G := by
  obtain ⟨A,r,⟨qa,ea⟩,l⟩ := ok.number h.ready.fields.pos stock read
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
