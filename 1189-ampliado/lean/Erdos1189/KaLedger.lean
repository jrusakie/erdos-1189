import Erdos1189.KaCharge

namespace Erdos1189.Dense
open Finset Filter Dc Ka Kc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {d : Choice} {v w S T : Scope} {a p q i j : ℕ}

theorem Running.axis_pos (h : r.Running d) (hv : v ∈ r.z.V) (hi : i ∈ v) :
    0 < r.z.axis d v i :=
  sum_pos (fun _ hp => (h.fit.offer.amounts _ hv _ hi _ hp).1)
    (h.good.field.haveLeaf _ (in_bands hv hi))

theorem Running.big_value (h : r.Running d) (hv : v ∈ r.paired) :
    r.value d v + 1 = r.share d v + ∑ p ∈ r.allLarge v, d v p := by
  have gv := (pair_mem hv).1
  have apart : Set.PairwiseDisjoint (v : Set ℕ) r.z.F :=
    fun _ _ _ _ ne => disjoint_left.mpr fun _ f g => ne (h.good.field.index f g)
  rw [pairLeaves hv,sum_biUnion apart]
  change r.value d v + 1 = r.share d v + ∑ i ∈ v, r.z.axis d v i
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp (pair_mem hv).2.1
  rw [value,share,prod_pair ne,prod_pair ne,sum_pair ne]
  have x := h.axis_pos gv (mem_insert_self ..)
  have y := h.axis_pos gv (mem_insert_of_mem (mem_singleton_self j))
  rw [Nat.sub_mul,mul_tsub,one_mul,mul_one]
  have le := Nat.le_mul_of_pos_right (r.z.axis d {i,j} i) y
  have le' := Nat.le_mul_of_pos_left (r.z.axis d {i,j} j - 1) x
  rw [mul_tsub,mul_one] at le'
  omega

theorem Running.direct_bill (h : r.Running d) (hv : v ∈ r.z.V) :
    ((r.data d).directStock v).card + (∑ p ∈ r.allLarge v, d v p) =
      (∑ c ∈ r.switches v, (c-1)) + (∑ p ∈ r.z.extras v, (p-1)) +
      (∑ p ∈ r.allLarge v, allow r.z.n r.z.D p) := by
  rw [Data.directStock,h.direct hv,h.cut hv]
  simp only [block,Multiset.card_add,rowsum_card,Multiset.card_replicate]
  rw [altered,sum_union (h.good.separate hv),←add_assoc,add_assoc]
  have left : ∑ p ∈ r.z.extras v, (r.data d).reduction v p =
       ∑ p ∈ r.z.extras v, (p-1) := by
    refine sum_congr rfl fun p hp => ?_
    change (if p ∈ r.z.extras v then _ else _) = _
    rw [ite_eq_left hp]
  have right : (∑ p ∈ r.allLarge v, (r.data d).reduction v p) +
      (∑ p ∈ r.allLarge v, d v p) = (∑ p ∈ r.allLarge v, allow r.z.n r.z.D p) := by
    rw [←sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have ne := disjoint_right.mp (h.good.separate hv) hp
    change (if p ∈ r.z.extras v then p-1 else allow r.z.n r.z.D p - d v p) + _ = _
    rw [ite_eq_right ne,Nat.sub_add_cancel (h.at_large hv hp).le]
  rw [left,right]

theorem Running.reprice (h : r.Running d) (hv : v ∈ r.paired) :
    ((r.data d).controls v).card + r.value d v + r.share r.z.star v =
    ((r.data r.z.star).controls v).card + r.value r.z.star v + r.share d v := by
  have a := h.direct_bill (pair_mem hv).1
  have b := h.good.cap.direct_bill (pair_mem hv).1
  have c := h.big_value hv
  have e := h.good.cap.big_value hv
  have sm : (r.data d).small v = ∅ := pair_sm hv
  have sm' : (r.data r.z.star).small v = ∅ := pair_sm hv
  rw [Data.controls,Data.controls,sm,sm',sum_empty,sum_empty,zero_add,zero_add,
    Multiset.card_add,Multiset.card_add]
  have f : (∑ i ∈ (r.data d).large v, (r.data d).largeStock v i) =
      ∑ i ∈ (r.data r.z.star).large v, (r.data r.z.star).largeStock v i := rfl
  rw [f]
  omega

theorem Running.exchange (h : r.Running d)
    (off : ∀ v ∈ r.z.V, v ∉ r.paired → d v = r.z.star v) (W : Stock) (low : ℕ) :
    r.price W low d + r.weightSum r.z.star = r.price W low r.z.star + r.weightSum d := by
  rw [price_eq,price_eq,←sum_component,←sum_component,add_assoc _ (∑ v ∈ r.z.V, r.subtotal d v) _,
    add_assoc _ (∑ v ∈ r.z.V, r.subtotal r.z.star v) _,←sum_add_distrib,
    ←sum_add_distrib]
  apply congrArg ((low + W.card + (∑ i ∈ r.large r.bands, (r.data r.z.star).sharedStock i).card) + ·)
  apply sum_congr rfl
  intro v hv
  by_cases q : v ∈ r.paired
  · simpa only [component,ite_eq_left q,subtotal] using h.reprice q
  simp only [component,ite_eq_right q,off_eq r (off v hv q)]

end Rig
end
end Erdos1189.Dense
