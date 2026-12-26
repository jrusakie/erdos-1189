import Erdos1189.KaTags
import Erdos1189.DaTerminal
import Erdos1189.KaShelf

/-! The selection of multipliers from DaLayout, with the hypotheses
on the old binary cycles replaced by a single block and the two
classes of exclusions. The layout, price, sets of rows and order
of the multipliers are exactly those of the main proof. -/
namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

namespace Layout
variable (z : Layout)

structure Admits : Prop where
  fields : Layer z.n z.D z.V z.F
  bpos : 2 ≤ z.b
  bsmall : z.b ≤ z.n
  plenty : supplyTags z.l z.f z.n (2*z.b)
  cheap : ∀ p ∈ z.L, 4*z.b*z.L.card < p
  one : z.l = 1
  fixed : ∀ p ∈ z.M, Nat.Prime p ∧ p ≤ z.n

structure Taken (d : Choice) : Prop where
  ready : z.Admits
  offer : Offering z.n z.D z.b z.V z.F d
  retained : ∀ v ∈ z.V, ∀ i ∈ v,
    ∃ p ∈ z.F i, ∀ q ∈ z.F i, z.star v q ≤ d v p

variable {z : Layout} {d : Choice} {v S T : Scope} {a p : ℕ}

theorem Admits.full (h : z.Admits) : z.Taken z.star := by
  refine ⟨h,cap_offering h.fields h.bpos h.bsmall,?_⟩
  intro v hv i hi
  exact exists_max_image _ _ (h.fields.haveLeaf _ (in_bands hv hi))

theorem Taken.maximum (h : z.Taken d) (hv : v ∈ z.V) :
    ∃ S ∈ prefixes z.F v, ∀ T ∈ prefixes z.F v, copies z.star v T ≤ copies d v S := by
  choose! u hu he using h.retained v hv
  have fld := h.ready.fields
  refine ⟨_,fld.assembly hu,?_⟩
  intro T ht
  obtain ⟨w,hw,rfl⟩ := prefix_select ht
  rw [copies,copies,prefix_prod fld hw,prefix_prod fld hu]
  exact prod_le_prod fun i hi => he i hi _ (hw i hi)

theorem Taken.sub (h : z.Taken d) (hv : v ∈ z.V) (hs : S ∈ prefixes z.F v) :
    z.take d v S ⊆ z.take z.star v S := by
  apply first_mono
  apply Finset.prod_le_prod
  intro p hp
  obtain ⟨i,hi,fi⟩ := mem_biUnion.mp (prefix_sub hs hp)
  exact (h.offer.amounts _ hv _ hi _ fi).2

theorem Taken.slack (h : z.Taken d) (hv : v ∈ z.V) (hs : S ∈ prefixes z.F v) :
    copies d v S ≤ (tags z.n z.l z.f z.L (room z.n z.D S)).card := by
  refine Ka.enough h.ready.plenty h.ready.cheap h.ready.bpos ?_ (h.offer.enough hv hs)
  exact (Nat.pow_le_pow_right h.ready.fields.pos (by decide : 50 ≤ 100)).trans
    (h.ready.fields.room_bounds hv hs).1

theorem Taken.card (h : z.Taken d) (hv : v ∈ z.V) (hs : S ∈ prefixes z.F v) :
    (z.take d v S).card = copies d v S :=
  first_card ((h.slack hv hs).trans (card_le_card room_sub))

theorem Taken.price (h : z.Taken d) (hv : v ∈ z.V) (hs : S ∈ prefixes z.F v)
    (ha : a ∈ z.take d v S) :
    0 < a ∧ a ≤ room z.n z.D S ∧ dlGood z.n z.l z.f a ∧ ∀ p ∈ z.L, ¬p ∣ a := by
  have cap := h.slack hv hs
  have low := (mem_tags.mp (first_subset (cap.trans (card_le_card room_sub)) ha))
  exact ⟨low.1.1,first_bound room_sub (fun _ hx => (mem_tags.mp hx).1.2) cap _ ha,low.2⟩

theorem Taken.grows (h : z.Taken d) (hv : v ∈ z.V) (hs : S ∈ prefixes z.F v)
    (ha : a ∈ z.take d v S) (hp : p ∈ z.high a) :
    p.Prime ∧ (z.n < p ∨ p ∈ z.M) ∧ p ≤ room z.n z.D S ∧ p ∉ z.L := by
  obtain ⟨ap,le,ac,out⟩ := h.price hv hs ha
  have div := face_dvd ac hp
  have e := (face_spec ac).1.2 _ hp
  exact ⟨e.1,e.2,(Nat.le_of_dvd ap div).trans le,fun x => out _ x div⟩

end Layout

end
end Erdos1189.Dense
