import Erdos1189.KaActual

/-! Distinct integer labels from DaTerminal. The gate interval is disjoint
from both kinds of leaves, even when some extras fall below other leaves. -/

namespace Erdos1189.Dense
open Finset Filter Dc Ka
open scoped Classical
noncomputable section

namespace Layout
variable {z : Layout} {d : Choice} {v w S T : Scope} {a p i : ℕ}

theorem Taken.lines (h : z.Taken d) (hv : v ∈ z.V) (hw : w ∈ z.V)
    (hs : S ∈ prefixes z.F v) (ht : T ∈ prefixes z.F w)
    {e g : Scope × ℕ} (he : e ∈ z.goods d v S) (hg : g ∈ z.goods d w T)
    (eq : e.2 = g.2) : v = w ∧ S = T := by
  obtain ⟨a,ha,rfl⟩ := mem_goods.mp he
  obtain ⟨b,hb,rfl⟩ := mem_goods.mp hg
  obtain ⟨sa,ua,_⟩ := h.price hv hs ha
  obtain ⟨sb,ub,_⟩ := h.price hw ht hb
  obtain ⟨e,g,_⟩ := prefix_identify h.ready.fields hv hw hs ht eq sa ua sb ub
  exact ⟨e,g⟩

theorem Taken.distinct (h : z.Taken d) :
    ((z.allGoods d).map Prod.snd).Nodup := by
  apply rowsum_snd
  · intro v hv
    apply rowsum_snd
    · intro S hs
      rw [goods, Multiset.map_map]
      apply (Multiset.nodup_map_iff_of_inj_on ?_).mpr (z.take d v S).nodup
      exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left (h.ready.fields.vol_pos hs) e
    · exact fun _ hs _ ht _ he _ hg e => (h.lines hv hv hs ht he hg e).2
  · intro v hv w hw e he g hg eq
    obtain ⟨S,hs,se⟩ := mem_rowsum.mp he
    obtain ⟨T,ht,tg⟩ := mem_rowsum.mp hg
    exact (h.lines hv hw hs ht se tg eq).1

theorem Taken.clean (h : z.Taken d) (hv : v ∈ z.V) (hs : S ∈ prefixes z.F v)
    (ha : a ∈ z.take d v S) : Disjoint S (z.high a) := by
  apply disjoint_left.mpr
  intro p hp hx
  have up := (h.grows hv hs ha hx).2.2.1
  have low := h.ready.fields.room_lt hv hs hp
  exact low.not_ge (up.trans (Nat.le_mul_of_pos_left _ h.ready.fields.pos))

theorem Taken.real (h : z.Taken d) :
    Fits z.n z.M (lowN z.n z.M) z.height (z.allGoods d) := by
  refine ⟨h.distinct,?_⟩
  intro e he
  obtain ⟨v,hv,m⟩ := mem_rowsum.mp he
  obtain ⟨S,hs,hg⟩ := mem_rowsum.mp m
  obtain ⟨a,ha,rfl⟩ := mem_goods.mp hg
  obtain ⟨_,le,af,_⟩ := h.price hv hs ha
  obtain ⟨up,_,b,hb,eq⟩ := face_spec af
  change Upper z.n z.M (S ∪ z.high a) ∧ volume S * a ≤ z.height ∧
    ∃ t, t ∣ lowN z.n z.M ∧ volume S * a = volume (S ∪ z.high a) * t
  refine ⟨⟨up.1.mono subset_union_right,?_⟩,?_,b,hb,?_⟩
  · intro p hp
    rcases mem_union.mp hp with x|x
    · obtain ⟨i,hi,fi⟩ := mem_biUnion.mp (prefix_sub hs x)
      obtain ⟨pr,lt,_⟩ := h.ready.leaf (in_bands hv hi) fi
      exact ⟨pr,Or.inl lt⟩
    · exact up.2 _ x
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (h.ready.fields.vol_pos hs)).mp le
  · change a = b * volume (z.high a) at eq
    rw [volume,volume,prod_union (h.clean hv hs ha),mul_assoc]
    exact congrArg (volume S * ·) (eq.trans (mul_comm ..))

theorem Taken.cost (h : z.Taken d) : (z.allGoods d).card = z.total d := by
  simp only [allGoods,rowsum_card,goods,Multiset.card_map]
  apply sum_congr rfl
  intro v hv
  rw [←show (∑ S ∈ prefixes z.F v, ∏ p ∈ S, d v p) = (∏ i ∈ v, z.axis d v i)
    from h.ready.fields.factor v _]
  exact sum_congr rfl fun S hs => h.card hv hs

theorem Admits.away (h : z.Admits) (hv : v ∈ z.V) (hs : S ∈ prefixes z.F v) :
    Disjoint S (shelf z.n z.D z.M) := by
  apply disjoint_left.mpr
  intro p hp hx
  rcases mem_union.mp hx with x|x
  · exact disjoint_left.mp (h.out hv hs) hp x
  obtain ⟨i,hi,fi⟩ := mem_biUnion.mp (prefix_sub hs hp)
  obtain ⟨l,u⟩ := mem_Ioc.mp x
  have b := h.fields.leaf_bounds (in_bands hv hi) fi
  rcases le_or_gt i (200*z.D) with le|gt
  · exact l.not_ge ((b.2.2.1 le).trans (Nat.pow_le_pow_right h.fields.pos (by omega)))
  exact (b.2.2.2 gt).not_ge (u.trans (Nat.pow_le_pow_right h.fields.pos (by omega)))

theorem Taken.many (h : z.Taken d) {e : Scope × ℕ} (he : e ∈ z.allGoods d) :
    2 ≤ (e.1 \ shelf z.n z.D z.M).card ∧ 3 ≤ e.1.card := by
  obtain ⟨v,hv,m⟩ := mem_rowsum.mp he
  obtain ⟨S,hs,hg⟩ := mem_rowsum.mp m
  obtain ⟨a,ha,rfl⟩ := mem_goods.mp hg
  have out := h.ready.away hv hs
  have two := h.ready.two hv hs
  change 2 ≤ ((S ∪ z.high a) \ shelf z.n z.D z.M).card ∧ 3 ≤ (S ∪ z.high a).card
  refine ⟨two.trans (card_le_card fun p hp => mem_sdiff.mpr
    ⟨mem_union_left _ hp, disjoint_left.mp out hp⟩),?_⟩
  have ne : (z.high a).Nonempty := (face_spec (h.price hv hs ha).2.2.1).1.1
  rw [card_union_of_disjoint (h.clean hv hs ha)]
  have := card_pos.mpr ne
  omega

end Layout

end
end Erdos1189.Dense
