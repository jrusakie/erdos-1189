import Erdos1189.KaLayout

/-! Prefix ordering and the use of every extra prime, under the relaxed
layout hypothesis. This is the argument of DaExtras. -/

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

namespace Layout
variable {z : Layout} {d : Choice} {v w S T : Scope} {a p i : ℕ}

theorem Admits.extra (h : z.Admits) (hv : v ∈ z.V) (hp : p ∈ z.extras v) :
    p.Prime ∧ z.n < p ∧ p ≤ z.n^(200*z.D-100) ∧ p ≤ z.n^(rank v) ∧ p ∉ z.L := by
  obtain ⟨S,hs,a,ha,e,off⟩ := mem_extras.mp hp
  obtain ⟨pr,up,le,out⟩ := h.full.grows hv hs ha e
  obtain ⟨_,_,u,b⟩ := h.fields.room_bounds hv hs
  exact ⟨pr,up.resolve_right off,le.trans u,
    le.trans ((Nat.le_mul_of_pos_left _ h.fields.pos).trans b),out⟩

theorem Admits.ordered (h : z.Admits) (hv : v ∈ z.V) (hw : w ∈ z.V) (r : rank v ≤ rank w) :
    Disjoint (z.extras v) (w.biUnion z.F) := by
  apply disjoint_left.mpr
  intro p hp hx
  obtain ⟨i,hi,fi⟩ := mem_biUnion.mp hx
  have up := (h.extra hv hp).2.2.2.1
  exact (h.fields.part fi).1.1.not_ge
    (up.trans (Nat.pow_le_pow_right h.fields.pos (r.trans (h.fields.good.rank_le hw hi))))

theorem Admits.bigout (h : z.Admits) (hv : v ∈ z.V) (hp : p ∈ z.extras v)
    (hi : i ∈ z.V.biUnion id) (lg : 200*z.D < i) (fi : p ∈ z.F i) : False := by
  have e := (h.extra hv hp).2.2.1
  exact ((h.fields.leaf_bounds hi fi).2.2.2 lg).not_ge
    (e.trans (Nat.pow_le_pow_right h.fields.pos (by omega)))

theorem Admits.leaf (h : z.Admits) (hi : i ∈ z.V.biUnion id) (hp : p ∈ z.F i) :
    p.Prime ∧ z.n < p ∧ p ∉ z.M := by
  have a : z.n < p := (Nat.le_self_pow (by decide : 100 ≠ 0) _).trans_lt
    (h.fields.leaf_bounds hi hp).1
  exact ⟨(h.fields.part hp).2,a,fun e => a.not_ge (h.fixed _ e).2⟩

theorem Admits.two (h : z.Admits) (hv : v ∈ z.V) (hs : S ∈ prefixes z.F v) :
    2 ≤ S.card := by
  obtain ⟨u,hu,rfl⟩ := prefix_select hs
  rw [card_image_of_injOn (h.fields.inj hu)]
  exact h.fields.good.length _ hv

theorem Admits.out (h : z.Admits) (hv : v ∈ z.V) (hs : S ∈ prefixes z.F v) :
    Disjoint S z.M := by
  apply disjoint_left.mpr
  intro p hp
  obtain ⟨i,hi,fi⟩ := mem_biUnion.mp (prefix_sub hs hp)
  exact (h.leaf (in_bands hv hi) fi).2.2

theorem Taken.used (h : z.Taken d) (hv : v ∈ z.V) (hp : p ∈ z.extras v) :
    ∃ S ∈ prefixes z.F v, ∃ T ∈ z.finalRows d v S, p ∈ T := by
  obtain ⟨R,hr,a,ha,e,_⟩ := mem_extras.mp hp
  obtain ⟨S,hs,lim⟩ := h.maximum hv
  have hh : a ∈ z.take d v S := first_mono (lim _ hr) _ ha
  exact ⟨S,hs,_,mem_rows.mpr ⟨_,hh,rfl⟩,mem_union_right _ e⟩

theorem Taken.count (h : z.Taken d) (hv : v ∈ z.V) (hs : S ∈ prefixes z.F v) :
    (z.finalRows d v S).card = copies d v S := by
  simp only [finalRows,goods,Multiset.card_map]
  exact h.card hv hs

end Layout

end
end Erdos1189.Dense
