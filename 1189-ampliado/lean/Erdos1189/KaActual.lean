import Erdos1189.KaExtras

/-! Only the markers actually occurring at full quotas are tested.
The protected prefix after adjustment still sees every one of them. -/
namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

namespace Layout
variable {z : Layout} {d : Choice} {v S T : Scope} {a p : ℕ}

def Q (z : Layout) := z.M.filter fun p =>
  ∃ v ∈ z.V, ∃ S ∈ prefixes z.F v, ∃ a ∈ z.take z.star v S, p ∈ z.high a

theorem Qsub (z : Layout) : z.Q ⊆ z.M := filter_subset ..

theorem Admits.Qfree (h : z.Admits) (hp : p ∈ z.Q) : p ∉ z.L := by
  obtain ⟨_,v,hv,S,hs,a,ha,e⟩ := mem_filter.mp hp
  exact (h.full.grows hv hs ha e).2.2.2

theorem Taken.seen (h : z.Taken d) (hp : p ∈ z.Q) :
    ∃ v ∈ z.V, ∃ S ∈ prefixes z.F v, ∃ T ∈ z.finalRows d v S, p ∈ T := by
  obtain ⟨_,v,hv,R,hr,a,ha,e⟩ := mem_filter.mp hp
  obtain ⟨S,hs,lim⟩ := h.maximum hv
  have hh : a ∈ z.take d v S := first_mono (lim _ hr) _ ha
  exact ⟨v,hv,S,hs,_,mem_rows.mpr ⟨_,hh,rfl⟩,mem_union_right _ e⟩

theorem mark_union (h : z.Admits) : z.M = z.f 0 := by
  simp [Layout.M,markers,h.one]

theorem Taken.read (h : z.Taken d) (hv : v ∈ z.V) (hs : S ∈ prefixes z.F v)
    (ht : T ∈ z.finalRows d v S) :
    S ⊆ T ∧ T ⊆ S ∪ z.Q ∪ z.extras v ∧ 2 ≤ (T ∩ z.Q).card := by
  obtain ⟨a,ha,rfl⟩ := mem_rows.mp ht
  have q (x) (hx : x ∈ z.high a) (mx : x ∈ z.M) : x ∈ z.Q :=
    mem_filter.mpr ⟨mx,v,hv,S,hs,a,h.sub hv hs ha,hx⟩
  refine ⟨subset_union_left,?_,?_⟩
  · intro p hp
    rcases mem_union.mp hp with x|x
    · exact mem_union_left _ (mem_union_left _ x)
    by_cases m : p ∈ z.M
    · exact mem_union_left _ (mem_union_right _ (q p x m))
    exact mem_union_right _ (mem_extras.mpr ⟨S,hs,a,h.sub hv hs ha,x,m⟩)
  · have m : 0 < z.l := h.ready.one.symm ▸ Nat.one_pos
    have r := (face_spec (h.price hv hs ha).2.2.1).2.1 0 m
    refine r.trans (card_le_card ?_)
    intro p hp
    obtain ⟨x,y⟩ := mem_inter.mp hp
    exact mem_inter.mpr ⟨mem_union_right _ x,q p x (by rwa [mark_union h.ready])⟩

theorem Admits.two_marks (h : z.Admits) (xs : z.V.Nonempty) : 2 ≤ z.Q.card := by
  obtain ⟨v,hv⟩ := xs
  obtain ⟨S,hs,_⟩ := h.full.maximum hv
  have sz := h.full.count hv hs
  have e : 0 < (z.finalRows z.star v S).card := by
    rw [sz]
    exact h.full.offer.positive hv hs
  obtain ⟨T,ht⟩ := Multiset.card_pos_iff_exists_mem.mp e
  exact (h.full.read hv hs ht).2.2.trans (card_le_card inter_subset_right)

end Layout
end
end Erdos1189.Dense
