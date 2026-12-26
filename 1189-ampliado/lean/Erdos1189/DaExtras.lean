import Erdos1189.DaLayout

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

namespace Layout
variable {z : Layout} {d : Choice} {v w S T : Scope} {a p i : ℕ}

theorem mem_extras :
    p ∈ z.extras v ↔ ∃ S ∈ prefixes z.F v, ∃ a ∈ z.take z.star v S, p ∈ z.high a ∧ p ∉ z.M := by
  simp only [extras,mem_biUnion,Finset.mem_sdiff]

theorem Legal.extra (h : z.Legal) (hv : v ∈ z.V) (hp : p ∈ z.extras v) :
    p.Prime ∧ z.n < p ∧ p ≤ z.n^(200*z.D-100) ∧ p ≤ z.n^(rank v) ∧ p ∉ z.L := by
  obtain ⟨S,hs,a,ha,e,off⟩ := mem_extras.mp hp
  obtain ⟨pr,up,le,out⟩ := h.full.grows hv hs ha e
  obtain ⟨_,_,u,b⟩ := h.fields.room_bounds hv hs
  exact ⟨pr,up.resolve_right off,le.trans u,
    le.trans ((Nat.le_mul_of_pos_left _ h.fields.pos).trans b),out⟩

theorem Legal.ordered (h : z.Legal) (hv : v ∈ z.V) (hw : w ∈ z.V) (r : rank v ≤ rank w) :
    Disjoint (z.extras v) (w.biUnion z.F) := by
  apply disjoint_left.mpr
  intro p hp hx
  obtain ⟨i,hi,fi⟩ := mem_biUnion.mp hx
  have up := (h.extra hv hp).2.2.2.1
  exact (h.fields.part fi).1.1.not_ge
    (up.trans (Nat.pow_le_pow_right h.fields.pos (r.trans (h.fields.good.rank_le hw hi))))

theorem Legal.bigout (h : z.Legal) (hv : v ∈ z.V) (hp : p ∈ z.extras v)
    (hi : i ∈ z.V.biUnion id) (lg : 200*z.D < i) (fi : p ∈ z.F i) : False := by
  have e := (h.extra hv hp).2.2.1
  exact ((h.fields.leaf_bounds hi fi).2.2.2 lg).not_ge
    (e.trans (Nat.pow_le_pow_right h.fields.pos (by omega)))

theorem Legal.leaf (h : z.Legal) (hi : i ∈ z.V.biUnion id) (hp : p ∈ z.F i) :
    p.Prime ∧ z.n < p ∧ p ∉ z.M := by
  have a : z.n < p := (Nat.le_self_pow (by decide : 100 ≠ 0) _).trans_lt
    (h.fields.leaf_bounds hi hp).1
  exact ⟨(h.fields.part hp).2,a,fun e => a.not_ge (h.fixed _ e).2⟩

theorem Legal.two (h : z.Legal) (hv : v ∈ z.V) (hs : S ∈ prefixes z.F v) :
    2 ≤ S.card := by
  obtain ⟨u,hu,rfl⟩ := prefix_select hs
  rw [card_image_of_injOn (h.fields.inj hu)]
  exact h.fields.good.length _ hv

theorem Legal.out (h : z.Legal) (hv : v ∈ z.V) (hs : S ∈ prefixes z.F v) :
    Disjoint S z.M := by
  apply disjoint_left.mpr
  intro p hp
  obtain ⟨i,hi,fi⟩ := mem_biUnion.mp (prefix_sub hs hp)
  exact (h.leaf (in_bands hv hi) fi).2.2

theorem mem_rows : T ∈ z.finalRows d v S ↔ ∃ a ∈ z.take d v S, S ∪ z.high a = T := by
  simp only [finalRows,goods,line,Multiset.mem_map,Finset.mem_val]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨_,ha,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,⟨a,ha,rfl⟩,rfl⟩

theorem Applied.used (h : z.Applied d) (hv : v ∈ z.V) (hp : p ∈ z.extras v) :
    ∃ S ∈ prefixes z.F v, ∃ T ∈ z.finalRows d v S, p ∈ T := by
  obtain ⟨R,hr,a,ha,e,_⟩ := mem_extras.mp hp
  obtain ⟨S,hs,lim⟩ := h.maximum hv
  have hh : a ∈ z.take d v S := first_mono (lim _ hr) _ ha
  exact ⟨S,hs,_,mem_rows.mpr ⟨_,hh,rfl⟩,mem_union_right _ e⟩

theorem Applied.read (h : z.Applied d) (hv : v ∈ z.V) (hs : S ∈ prefixes z.F v)
    (ht : T ∈ z.finalRows d v S) :
    S ⊆ T ∧ T ⊆ S ∪ z.M ∪ z.extras v ∧ Reads z.l z.f T := by
  obtain ⟨a,ha,rfl⟩ := mem_rows.mp ht
  refine ⟨subset_union_left,?_,?_⟩
  · intro p hp
    rcases mem_union.mp hp with x|x
    · exact mem_union_left _ (mem_union_left _ x)
    by_cases off : p ∈ z.M
    · exact mem_union_left _ (mem_union_right _ off)
    exact mem_union_right _ (mem_extras.mpr ⟨S,hs,a,h.sub hv hs ha,x,off⟩)
  · intro i hi
    have r := (face_spec (h.price hv hs ha).2.2.1).2.1 i hi
    exact r.trans (card_le_card (inter_subset_inter subset_union_right Subset.rfl))

theorem Applied.count (h : z.Applied d) (hv : v ∈ z.V) (hs : S ∈ prefixes z.F v) :
    (z.finalRows d v S).card = copies d v S := by
  simp only [finalRows,goods,Multiset.card_map]
  exact h.card hv hs

end Layout

end
end Erdos1189.Dense
