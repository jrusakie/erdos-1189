import Erdos1189.Aislar
import Mathlib.Data.Finset.Prod
namespace Ensamblar
open Finset
variable {J I P A X : Type} [DecidableEq J] [DecidableEq I]
  [DecidableEq P] [DecidableEq A] [DecidableEq X] [Fintype J]

theorem group (parent : Finset P) (child : J → Finset A)
    (link : J → Finset (P × A)) (H : J → Finset I)
    (s : J → I → Finset X) (b : J → I → Finset (A × X)) (d : J → I → ℕ)
    (budget : ∀ j i, (b j i).card + d j i ≤ (s j i).card)
    (one : ∀ j, (link j).card ≤ 1)
    (space : ∀ j, (H j).card < (child j).card)
    (room : (univ.filter (fun j => (H j).card + (link j).card ≥
      (child j).card)).card < parent.card) :
    ∃ p ∈ parent, ∃ a : J → A, ∀ j,
      a j ∈ child j ∧ (p,a j) ∉ link j ∧
      (∀ i, d j i ≤ (s j i \ Aislar.lost (b j i) (a j) (s j i)).card) ∧
      (∀ i ∈ H j, (s j i).card ≤
        2*(s j i \ Aislar.lost (b j i) (a j) (s j i)).card) := by
  let tight := univ.filter (fun j => (H j).card + (link j).card ≥ (child j).card)
  let bad := fun j => (link j).image Prod.fst
  have bound (T : Finset J) : (T.biUnion bad).card ≤ T.card := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j t hj ih =>
      rw [biUnion_insert,card_insert_of_notMem hj]
      have h : (bad j).card ≤ 1 := card_image_le.trans (one j)
      exact le_trans (card_union_le _ _) (by omega)
  obtain ⟨p,hp,good⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (bound tight) room)
  refine ⟨p,hp,?_⟩
  refine Classical.axiomOfChoice (β := fun _ : J => A)
    (r := fun j a => a ∈ child j ∧ (p,a) ∉ link j ∧
      (∀ i, d j i ≤ (s j i \ Aislar.lost (b j i) a (s j i)).card) ∧
      (∀ i ∈ H j, (s j i).card ≤ 2*(s j i \ Aislar.lost (b j i) a (s j i)).card)) ?_
  intro j
  let L := Aislar.lost (link j) p (child j)
  have size : (H j).card + L.card < (child j).card := by
    by_cases h : j ∈ tight
    · have he : L = ∅ := by
        apply eq_empty_of_forall_notMem
        intro a ha
        exact good (mem_biUnion.mpr ⟨j,h,mem_image.mpr
          ⟨(p,a),(mem_filter.mp ha).2,rfl⟩⟩)
      simpa [he] using space j
    · simp [tight] at h
      have hl : L.card ≤ (link j).card := Aislar.load _ _ _
      omega
  obtain ⟨a,ha,hl,hs⟩ := Aislar.isolate (H j) (child j) L (s j) (b j) (d j)
    (budget j) size
  exact ⟨a,ha,fun e => hl (mem_filter.mpr ⟨ha,e⟩),hs⟩
theorem pointed (parent : Finset P) (child : J → Finset A)
    (link : J → Finset (P × A)) (U : J → Finset I)
    (s : J → I → Finset X) (b : J → I → Finset (A × X)) (d : J → I → ℕ)
    (j₀ : J) (i₀ : I) (mem : i₀ ∈ U j₀)
    (budget : ∀ j i, (b j i).card + d j i ≤ (s j i).card)
    (one : ∀ j, (link j).card ≤ 1)
    (space : ∀ j, (U j).card < (child j).card)
    (room : Fintype.card J ≤ parent.card)
    (gain : ℕ) (large : 2*(d j₀ i₀ + gain) ≤ (s j₀ i₀).card)
    (slack : gain = 0 ∨ Fintype.card J < parent.card ∨
      (U j₀).card + (link j₀).card < (child j₀).card) :
    ∃ p ∈ parent, ∃ a : J → A,
      (∀ j, a j ∈ child j ∧ (p,a j) ∉ link j) ∧
      (∀ j, ∀ i ∈ U j, (j,i) ≠ (j₀,i₀) →
        (s j i).card ≤ 2*(s j i \ Aislar.lost (b j i) (a j) (s j i)).card) ∧
      d j₀ i₀ + gain ≤ (s j₀ i₀ \ Aislar.lost (b j₀ i₀) (a j₀) (s j₀ i₀)).card := by
  let H := fun j => if j = j₀ ∧ gain = 0 then (U j).erase i₀ else U j
  have sub (j : J) : (H j).card ≤ (U j).card := by
    apply card_le_card
    unfold H
    split
    · exact erase_subset _ _
    · exact Subset.rfl
  let T := univ.filter (fun j => (H j).card + (link j).card ≥ (child j).card)
  have size : T.card < parent.card := by
    by_cases h : Fintype.card J < parent.card
    · exact lt_of_le_of_lt (card_le_univ _) h
    have skip : j₀ ∉ T := by
      simp only [T, mem_filter, mem_univ, true_and, not_le]
      rcases slack with z | z | z
      · simp only [H,z,and_self,ite_true,card_erase_of_mem mem]
        have := card_pos.mpr ⟨_,mem⟩
        have := space j₀
        have := one j₀
        omega
      · contradiction
      · have := sub j₀
        omega
    have lt : T ⊂ univ := ⟨subset_univ _,fun hh => skip (hh (mem_univ _))⟩
    exact lt_of_lt_of_le (card_lt_card lt) (by simpa using room)
  obtain ⟨p,hp,a,ha⟩ := group parent child link H s b d budget one
    (fun j => lt_of_le_of_lt (sub j) (space j)) size
  refine ⟨p,hp,a,fun j => ⟨(ha j).1,(ha j).2.1⟩,?_,?_⟩
  · intro j i hi ne
    apply (ha j).2.2.2 i
    unfold H
    split
    · rename_i h
      exact mem_erase.mpr ⟨fun e => ne (Prod.ext h.1 e),hi⟩
    · exact hi
  · by_cases z : gain = 0
    · simpa [z] using (ha j₀).2.2.1 i₀
    have := (ha j₀).2.2.2 i₀ (by simpa [H,z] using mem)
    omega

omit [DecidableEq X] in
theorem pair {Y : Type} (S : Finset X) (T : Finset Y) (F : Finset (X × Y))
    (d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (hs : d ≤ S.card) (ht : e ≤ T.card) (hf : F.card ≤ d*e)
    (extra : d < S.card ∨ e < T.card ∨ F.card < d*e) :
    ∃ x ∈ S, ∃ y ∈ T, (x,y) ∉ F := by
  have lt : F.card < (S ×ˢ T).card := by
    rw [card_product]
    rcases extra with l | r | f
    · exact lt_of_le_of_lt hf (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right l he)
        (Nat.mul_le_mul_left _ ht))
    · exact lt_of_le_of_lt hf (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left r hd)
        (Nat.mul_le_mul_right _ hs))
    · exact lt_of_lt_of_le f (Nat.mul_le_mul hs ht)
  obtain ⟨⟨x,y⟩,h,n⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨x,(mem_product.mp h).1,y,(mem_product.mp h).2,n⟩
end Ensamblar
