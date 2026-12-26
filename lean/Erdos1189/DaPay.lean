import Erdos1189.DaRig

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

def Safe (n : ℕ) (M S : Scope) : Prop :=
  Upper n M S ∧ (S.card ≤ 2 ∨ (S \ M).card ≤ 1)

structure Pay (n : ℕ) (M : Scope) (a b : ℕ) (W : Stock) : Prop where
  size : W.card ≤ n^a
  charge : ∀ S ∈ W, Safe n M S ∧ volume S * W.count S ≤ n^b

namespace Pay
variable {ι : Type} {n a b c e : ℕ} {M S T : Scope} {W U : Stock}
    {I : Finset ι} {ws : ι → Stock}

theorem up (h : Pay n M a b W) (hn : 0 < n) (x : a ≤ c) (y : b ≤ e) :
    Pay n M c e W :=
  ⟨h.size.trans (Nat.pow_le_pow_right hn x),fun _ hs =>
    ⟨(h.charge _ hs).1,(h.charge _ hs).2.trans (Nat.pow_le_pow_right hn y)⟩⟩

theorem limit (h : Pay n M a b W) (S : Scope) : volume S * W.count S ≤ n^b := by
  by_cases e : S ∈ W
  · exact (h.charge S e).2
  rw [Multiset.count_eq_zero_of_notMem e,mul_zero]
  exact Nat.zero_le _

theorem add (h : Pay n M a b W) (k : Pay n M a b U) (hn : 2 ≤ n) :
    Pay n M (a+1) (b+1) (W+U) := by
  have two (x y m : ℕ) (le : x ≤ n^m) (le' : y ≤ n^m) : x+y ≤ n^(m+1) := by
    rw [pow_succ']
    exact (show x+y ≤ 2*n^m by omega).trans (Nat.mul_le_mul_right _ hn)
  refine ⟨by rw [Multiset.card_add]; exact two _ _ _ h.size k.size,?_⟩
  intro S hs
  have sa := (Multiset.mem_add.mp hs).elim (fun e => (h.charge S e).1)
    (fun e => (k.charge S e).1)
  exact ⟨sa,by rw [Multiset.count_add,mul_add]; exact two _ _ _ (h.limit S) (k.limit S)⟩

theorem total (h : ∀ i ∈ I, Pay n M a b (ws i)) (x : I.card ≤ n^c) :
    (∑ i ∈ I, ws i).card ≤ n^(c+a) := by
  rw [rowsum_card,pow_add]
  refine (sum_le_sum (fun i hi => (h i hi).size)).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  exact Nat.mul_le_mul_right _ x

theorem many (h : ∀ i ∈ I, Pay n M a b (ws i)) (x : I.card ≤ n) :
    Pay n M (a+1) (b+1) (∑ i ∈ I, ws i) := by
  have sz := total h (c:=1) (by simpa)
  rw [add_comm 1 a] at sz
  refine ⟨sz,fun S hs => ?_⟩
  obtain ⟨i,hi,e⟩ := mem_rowsum.mp hs
  refine ⟨((h i hi).charge _ e).1,?_⟩
  rw [rowsum_count,mul_sum,pow_succ']
  refine (sum_le_sum (fun j hj => (h j hj).limit S)).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  exact Nat.mul_le_mul_right _ x

theorem sparse (h : ∀ i ∈ I, Pay n M a b (ws i)) (hn : 2 ≤ n) (x : I.card ≤ n^c)
    (g : ι → ℕ) (inj : Set.InjOn g I)
    (anchors : ∀ i ∈ I, ∀ T ∈ ws i, T.card ≤ 2 ∧ g i ∈ T) :
    Pay n M (c+a) (b+1) (∑ i ∈ I, ws i) := by
  refine ⟨total h x,fun S hs => ?_⟩
  obtain ⟨i,hi,e⟩ := mem_rowsum.mp hs
  refine ⟨((h i hi).charge _ e).1,?_⟩
  let R := I.filter fun j => S ∈ ws j
  have eq : ∑ j ∈ R, (ws j).count S = ∑ j ∈ I, (ws j).count S :=
    sum_subset (filter_subset _ _) fun j hj off =>
      Multiset.count_eq_zero_of_notMem (fun m => off (mem_filter.mpr ⟨hj,m⟩))
  have card : R.card ≤ n := calc
    _ = (R.image g).card := (card_image_of_injOn (inj.mono (filter_subset _ _))).symm
    _ ≤ S.card := card_le_card (image_subset_iff.mpr fun j hj =>
      (anchors _ (mem_filter.mp hj).1 _ (mem_filter.mp hj).2).2)
    _ ≤ n := (anchors i hi S e).1.trans hn
  rw [rowsum_count,←eq,mul_sum,pow_succ']
  refine (sum_le_sum (s:=R) (fun j hj => (h j (mem_filter.mp hj).1).limit S)).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  exact Nat.mul_le_mul_right _ card

theorem line (ok : Safe n M S) {q : ℕ} (cq : q ≤ n^a) (ht : volume S * q ≤ n^b) :
    Pay n M a b (block S q) := by
  refine ⟨by simpa [block],fun T h => ?_⟩
  obtain ⟨_,rfl⟩ := Multiset.mem_replicate.mp h
  exact ⟨ok,by rw [block,Multiset.count_replicate_self]; exact ht⟩

end Pay

end
end Erdos1189.Dense
