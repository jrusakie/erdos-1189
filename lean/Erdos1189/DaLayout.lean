import Erdos1189.DaTags
import Erdos1189.DaLoad

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

structure Layout where
  n : ℕ
  D : ℕ
  b : ℕ
  V : Pattern
  F : ℕ → Scope
  l : ℕ
  f : ℕ → Scope
  L : Scope

abbrev Choice := BandSet → ℕ → ℕ

namespace Layout
variable (z : Layout)

def height := z.n^(600*z.D)
def M := markers z.l z.f
def star := cap z.n z.D z.b
def labels := tags z.n z.l z.f z.L z.height
def take (d : Choice) (v S : Scope) := first z.labels (copies d v S)
def high (a : ℕ) := face z.n z.l z.f a
def extras (v : Scope) := (prefixes z.F v).biUnion fun S =>
  (z.take z.star v S).biUnion fun a => z.high a \ z.M
def line (S : Scope) (a : ℕ) : Scope × ℕ := (S ∪ z.high a,volume S * a)
def goods (d : Choice) (v S : Scope) : Goods := (z.take d v S).val.map (z.line S)
def finalRows (d : Choice) (v S : Scope) := (z.goods d v S).map Prod.fst
def allGoods (d : Choice) : Goods := ∑ v ∈ z.V, ∑ S ∈ prefixes z.F v, z.goods d v S
def axis (d : Choice) (v : Scope) (i : ℕ) := ∑ p ∈ z.F i, d v p
def total (d : Choice) := ∑ v ∈ z.V, ∏ i ∈ v, z.axis d v i

structure Legal : Prop where
  fields : Layer z.n z.D z.V z.F
  bpos : 2 ≤ z.b
  bsmall : z.b ≤ z.n
  plenty : Tagged z.n z.b z.l z.f z.L
  cycles : Markers z.l z.f
  ample : z.V.card < 2 ^ z.l
  used : 0 < z.l
  fixed : ∀ p ∈ z.M, Nat.Prime p ∧ p ≤ z.n

structure Applied (d : Choice) : Prop where
  ready : z.Legal
  offer : Offering z.n z.D z.b z.V z.F d
  retained : ∀ v ∈ z.V, ∀ i ∈ v,
    ∃ p ∈ z.F i, ∀ q ∈ z.F i, z.star v q ≤ d v p

variable {z : Layout} {d : Choice} {v S T : Scope} {a p : ℕ}

theorem Legal.full (h : z.Legal) : z.Applied z.star := by
  refine ⟨h,cap_offering h.fields h.bpos h.bsmall,?_⟩
  intro v hv i hi
  exact exists_max_image _ _ (h.fields.haveLeaf _ (in_bands hv hi))

theorem Applied.maximum (h : z.Applied d) (hv : v ∈ z.V) :
    ∃ S ∈ prefixes z.F v, ∀ T ∈ prefixes z.F v, copies z.star v T ≤ copies d v S := by
  choose! u hu he using h.retained v hv
  have fld := h.ready.fields
  refine ⟨_,fld.assembly hu,?_⟩
  intro T ht
  obtain ⟨w,hw,rfl⟩ := prefix_select ht
  rw [copies,copies,prefix_prod fld hw,prefix_prod fld hu]
  exact prod_le_prod fun i hi => he i hi _ (hw i hi)

theorem Applied.sub (h : z.Applied d) (hv : v ∈ z.V) (hs : S ∈ prefixes z.F v) :
    z.take d v S ⊆ z.take z.star v S := by
  apply first_mono
  apply Finset.prod_le_prod
  intro p hp
  obtain ⟨i,hi,fi⟩ := mem_biUnion.mp (prefix_sub hs hp)
  exact (h.offer.amounts _ hv _ hi _ fi).2

theorem Applied.slack (h : z.Applied d) (hv : v ∈ z.V) (hs : S ∈ prefixes z.F v) :
    copies d v S ≤ (tags z.n z.l z.f z.L (room z.n z.D S)).card := by
  refine enough_tags h.ready.plenty h.ready.bpos h.ready.fields.pos ?_ (h.offer.enough hv hs)
  exact (Nat.pow_le_pow_right h.ready.fields.pos (by decide : 50 ≤ 100)).trans
    (h.ready.fields.room_bounds hv hs).1

theorem room_sub {z : Layout} {S : Scope} :
    tags z.n z.l z.f z.L (room z.n z.D S) ⊆ z.labels := tags_mono (Nat.div_le_self ..)

theorem Applied.card (h : z.Applied d) (hv : v ∈ z.V) (hs : S ∈ prefixes z.F v) :
    (z.take d v S).card = copies d v S :=
  first_card ((h.slack hv hs).trans (card_le_card room_sub))

theorem Applied.price (h : z.Applied d) (hv : v ∈ z.V) (hs : S ∈ prefixes z.F v)
    (ha : a ∈ z.take d v S) :
    0 < a ∧ a ≤ room z.n z.D S ∧ dlGood z.n z.l z.f a ∧ ∀ p ∈ z.L, ¬p ∣ a := by
  have cap := h.slack hv hs
  have low := (mem_tags.mp (first_subset (cap.trans (card_le_card room_sub)) ha))
  exact ⟨low.1.1,first_bound room_sub (fun _ hx => (mem_tags.mp hx).1.2) cap _ ha,low.2⟩

theorem Applied.grows (h : z.Applied d) (hv : v ∈ z.V) (hs : S ∈ prefixes z.F v)
    (ha : a ∈ z.take d v S) (hp : p ∈ z.high a) :
    p.Prime ∧ (z.n < p ∨ p ∈ z.M) ∧ p ≤ room z.n z.D S ∧ p ∉ z.L := by
  obtain ⟨ap,le,ac,out⟩ := h.price hv hs ha
  have div := face_dvd ac hp
  have e := (face_spec ac).1.2 _ hp
  exact ⟨e.1,e.2,(Nat.le_of_dvd ap div).trans le,fun x => out _ x div⟩

end Layout

end
end Erdos1189.Dense
