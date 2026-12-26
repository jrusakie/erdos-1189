import Erdos1189.DenseStock
import Mathlib.Data.Multiset.UnionInter
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Erdos1189.Dense
open Finset
open scoped Classical
noncomputable section

variable {ι α β : Type} {I : Finset ι} {W : ι → Multiset α} {x : α}

theorem mem_rowsum : x ∈ ∑ i ∈ I, W i ↔ ∃ i ∈ I, x ∈ W i := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I h ih => simp [sum_insert h,ih]

theorem rowsum_map (f : α → β) (I : Finset ι) (W : ι → Multiset α) :
    (∑ i ∈ I, W i).map f = ∑ i ∈ I, (W i).map f := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I h ih => simp [sum_insert h,ih]

theorem rowsum_card (I : Finset ι) (W : ι → Multiset α) :
    (∑ i ∈ I, W i).card = ∑ i ∈ I, (W i).card := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I h ih => simp [sum_insert h,ih]

theorem rowsum_count [DecidableEq α] (x : α) (I : Finset ι) (W : ι → Multiset α) :
    (∑ i ∈ I, W i).count x = ∑ i ∈ I, (W i).count x := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I h ih => simp [sum_insert h,ih]

theorem rowsum_nodup (each : ∀ i ∈ I, (W i).Nodup)
    (apart : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ W i, x ∈ W j → i = j) :
    (∑ i ∈ I, W i).Nodup := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I h ih =>
    rw [sum_insert h,Multiset.nodup_add]
    refine ⟨each i (mem_insert_self ..),ih (fun j hj => each _ (mem_insert_of_mem hj))
      (fun j hj k hk => apart _ (mem_insert_of_mem hj) _ (mem_insert_of_mem hk)),?_⟩
    apply Multiset.disjoint_left.mpr
    intro x hx hh
    obtain ⟨j,hj,e⟩ := mem_rowsum.mp hh
    exact h (apart i (mem_insert_self ..) j (mem_insert_of_mem hj) x hx e ▸ hj)

theorem rowsum_snd (I : Finset ι) (P : ι → Goods)
    (each : ∀ i ∈ I, ((P i).map Prod.snd).Nodup)
    (apart : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ P i, ∀ y ∈ P j, x.2 = y.2 → i = j) :
    ((∑ i ∈ I, P i).map Prod.snd).Nodup := by
  rw [rowsum_map]
  apply rowsum_nodup each
  intro i hi j hj a ha hb
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨y,hy,e⟩ := Multiset.mem_map.mp hb
  exact apart _ hi _ hj _ hx _ hy e.symm

end
end Erdos1189.Dense
