import Erdos1189.PlaceRows
/-! Global accounting for repeated choices. Every index chosen with a single
live coordinate is now complete and can have no further such appearance. -/
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R : Finset I} {j : J} {s : ℕ}
variable {d b h c k : ℕ} {a : I → J → ℕ} {i : I} {x : J → ℕ}
variable {L : List J} {P Q X : ℕ → Finset I} {n l : ℕ}

def single (S : I → Finset J) (U : Finset J) (L : List J)
    (P : ℕ → Finset I) (n : ℕ) :=
  (P n).filter fun i => (live S (U \ seen L n) i).card = 1

theorem seen_not (y : Timeline D S U A d s b c h L P Q) (t : n < L.length)
    (m : i ∈ P n) : i ∉ inside S A U (seen L n) := by
  intro l
  obtain ⟨f,g⟩ := mem_inter.mp (((y.2.2 _ t).2.1.2.2.1 i m).1)
  exact (mem_sdiff.mp f).2 ((member_inside.mp l).2 _ (mem_sdiff.mp f).1 g)

theorem single_complete (y : Timeline D S U A d s b c h L P Q) (t : n < L.length)
    (m : i ∈ single S U L P n) :
    i ∈ inside S A U (seen L (n+1)) := by
  obtain ⟨z,e⟩ := mem_filter.mp m
  have p := (y.2.2 _ t).2.1
  have f := (p.2.2.1 _ z).1
  refine member_inside.mpr ⟨(y.2.2 _ t).1 (p.1 z),fun j u r => ?_⟩
  rw [seen_add t]
  by_cases g : j ∈ seen L n
  · exact mem_insert_of_mem g
  · have m : j ∈ live S (U \ seen L n) i := mem_inter.mpr ⟨mem_sdiff.mpr ⟨u,g⟩,r⟩
    exact mem_insert.mpr (Or.inl (card_le_one.mp e.le _ m _ f))

theorem single_disjoint (y : Timeline D S U A d s b c h L P Q)
    (e : n < l) (t : l < L.length) :
    Disjoint (single S U L P n) (P l) := by
  refine disjoint_left.mpr fun i m r => seen_not y t r ?_
  obtain ⟨p,o⟩ := member_inside.mp (single_complete y (e.trans t) m)
  exact member_inside.mpr ⟨p,fun j g b => seen_mono e (o j g b)⟩

theorem many_singles (y : Timeline D S U A d s b c h L P Q) :
    ∑ n ∈ range L.length, (single S U L P n).card ≤ (prior P L.length).card := by
  have e : (↑(range L.length) : Set ℕ).PairwiseDisjoint (single S U L P) := by
    intro n a l b u
    rcases u.lt_or_gt with t|t
    · exact (single_disjoint y t (mem_range.mp b)).mono_right (filter_subset _ _)
    · exact ((single_disjoint y t (mem_range.mp a)).mono_right (filter_subset _ _)).symm
  rw [←card_biUnion e]
  exact card_le_card (biUnion_mono fun _ _ => filter_subset _ _)

theorem prior_alloc (z : Alloc S U A L P X l) (t : n ≤ l) : prior P n ⊆ prior X n := by
  intro i m
  obtain ⟨r,h,g⟩ := mem_prior.mp m
  by_cases w : i ∈ prior X r
  · exact prior_mono h.le w
  exact mem_prior.mpr ⟨r,h,(z r (h.trans_le t)).2.2.2 (mem_sdiff.mpr ⟨g,w⟩)⟩

theorem chosen_or_complete (z : Alloc S U A L P X l) (t : n < l)
    (m : i ∈ X n) : i ∈ P n ∨ i ∈ inside S A U (seen L (n+1)) := by
  apply (mem_union.mp ((z n t).1 m)).imp_left
  intro w
  rw [prior_add] at w
  exact (mem_union.mp w).resolve_right (fun k =>
    disjoint_left.mp (z n t).2.1 m (prior_alloc z t.le k))

theorem count_fresh (y : Timeline D S U A d s b c h L P Q)
    (z : Alloc S U A L P X L.length) (e : n ≤ L.length) :
    ∑ l ∈ range n, (X l ∩ P l).card = (prior P n).card := by
  induction n with
  | zero => simp [prior]
  | succ n ih =>
    have t : n < L.length := e
    have q : X n ∩ P n = P n \ prior P n := by
      ext i
      rw [mem_inter,mem_sdiff]
      constructor
      · exact fun g => ⟨g.2,fun b => disjoint_left.mp (z _ t).2.1 g.1 (prior_alloc z t.le b)⟩
      · intro g
        refine ⟨(z n t).2.2.2 (mem_sdiff.mpr ⟨g.1,fun k => ?_⟩),g.1⟩
        have u := allocated (n:=n) (S:=S) (U:=U) (A:=A) (L:=L) (P:=P)
          (X:=X) (fun r h => z r (h.trans t)) k
        exact seen_not y t g.1 ((mem_union.mp u).resolve_left g.2)
    rw [sum_range_succ,ih t.le,q,prior_add]
    have w := card_union_add_card_inter (P n) (prior P n)
    have v := card_sdiff_add_card_inter (P n) (prior P n)
    omega


def total (P : ℕ → Finset I) (n : ℕ) := ∑ i ∈ range n, (P i).card

def exceptions (S : I → Finset J) (U : Finset J) (L : List J)
    (P X : ℕ → Finset I) (n : ℕ) := X n \ single S U L P n

theorem single_sum (S : I → Finset J) (U : Finset J) (L : List J) (P : ℕ → Finset I) :
    total (exceptions S U L P P) L.length + total (single S U L P) L.length =
      total P L.length := by
  rw [total,total,total,←sum_add_distrib]
  exact sum_congr rfl fun n _ => card_sdiff_add_card_eq_card
    (show single S U L P n ⊆ P n from filter_subset _ _)

theorem double_charge (y : Timeline D S U A d s b c h L P Q)
    (z : Alloc S U A L P X L.length) :
    total (exceptions S U L P X) L.length ≤ 2 * total (exceptions S U L P P) L.length := by
  have b := count_fresh y z le_rfl
  have e := many_singles y
  have s := single_sum S U L P
  have t : total (exceptions S U L P X) L.length + (prior P L.length).card ≤
      total P L.length + total (exceptions S U L P P) L.length := by
    rw [←b,total,total,total,←sum_add_distrib,←sum_add_distrib]
    refine sum_le_sum fun n m => ?_
    have f : X n \ single S U L P n ⊆
        (X n \ P n) ∪ (P n \ single S U L P n) := by
      intro i k
      obtain ⟨l,r⟩ := mem_sdiff.mp k
      by_cases t : i ∈ P n
      · exact mem_union_right _ (mem_sdiff.mpr ⟨t,r⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨l,t⟩)
    have g := (card_le_card f).trans (card_union_le _ _)
    have h := (z n (mem_range.mp m)).2.2.1
    have := card_sdiff_add_card_inter (X n) (P n)
    unfold exceptions
    omega
  change total (single S U L P) L.length ≤ _ at e
  omega

theorem charge_certificate [Fintype J] (w : Core D S U A) (q : Active S A U)
    (v : ∀ i, (D i).Nonempty) (p : Scales k d s b c h) (e : A.card ≤ k) :
    ∃ L P Q X, Timeline D S U A d s b c h L P Q ∧ L.toFinset = U ∧
      Alloc S U A L P X L.length ∧
      total (exceptions S U L P X) L.length ≤ 2 * total (exceptions S U L P P) L.length := by
  obtain ⟨L,P,Q,y,f⟩ := timeline_exists w q v p e
  obtain ⟨X,z⟩ := alloc_exists y le_rfl
  exact ⟨_,_,_,_,y,f,z,double_charge y z⟩

end
end Erdos1189.Incidence
