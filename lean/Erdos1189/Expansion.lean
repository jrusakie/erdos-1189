import Erdos1189.Matching
import Erdos1189.Digits

/-!
# Strict expansion for a minimal cover of a product

For every nonempty set of active coordinates there are strictly more
boxes touching those coordinates than the sum of their alphabet sizes
minus one per coordinate. A matching to spare letters would let us
discard all those boxes at once.
-/

noncomputable section
open scoped Classical
open Finset
namespace Erdos1189

variable {I J : Type*} {D : J → Type*} [Fintype I] [∀ j, Fintype (D j)]
variable [∀ j, Nonempty (D j)]

abbrev Slot {K : Type*} (B : K → Type*) [∀ k, Fintype (B k)] :=
  Σ k, Fin (Fintype.card (B k) - 1)

def touches (S : I → Finset J) (i : I) (q : Slot D) : Prop := q.fst ∈ S i

theorem unused_letter {A : Type*} [Fintype A] (a : A → Word D)
    (f : A → Slot D) (hf : Function.Injective f) (j : J) :
    ∃ b : D j, ∀ i, (f i).fst = j → b ≠ a i j := by
  let T := univ.filter (fun i => (f i).fst = j)
  let g (i : A) := (f i).snd.val
  have hc : T.card ≤ (range (Fintype.card (D j) - 1)).card := by
    refine card_le_card_of_injOn g ?_ ?_
    · intro i hi
      have he := (mem_filter.mp hi).2
      rw [mem_coe, mem_range, ← he]
      exact (f i).snd.isLt
    · intro i hi b hb h
      have he := (mem_filter.mp hi).2.trans (mem_filter.mp hb).2.symm
      apply hf
      change (f i).snd.val = (f b).snd.val at h
      generalize f i = u, f b = v at he h ⊢
      rcases u with ⟨p, m⟩
      rcases v with ⟨q, n⟩
      change p = q at he
      subst q
      simp only [Fin.val_inj] at h
      exact congrArg (Sigma.mk p) h
  rw [card_range] at hc
  have hpos : 0 < Fintype.card (D j) := Fintype.card_pos
  have hlt : (T.image (fun i => a i j)).card < (univ : Finset (D j)).card := by
    rw [card_univ]
    exact lt_of_le_of_lt (card_image_le.trans hc) (by omega)
  obtain ⟨b, -, hb⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨b, fun i h he => hb (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, he.symm⟩)⟩

def Minimal (S : I → Finset J) (a : I → Word D) : Prop :=
  (∀ x, ∃ i, x ∈ cylinder (S i) (a i)) ∧
  ∀ i, ∃ x, ∀ b, x ∈ cylinder (S b) (a b) → b = i

theorem strict_expansion (S : I → Finset J) (a : I → Word D)
    (h : Minimal S a) (U : Finset (Slot D)) (hu : U.Nonempty)
    (hu' : ∀ q ∈ U, ∃ i, q.fst ∈ S i) :
    U.card < (neighbours (touches S) U).card := by
  by_contra! hbad
  obtain ⟨V, hv, ⟨q, hq⟩, f, hf, he⟩ := match_neighbours (touches S) U hu hbad
  choose z hz using unused_letter (fun i => a i.val) f hf
  obtain ⟨i, hi⟩ := hu' q (hv hq)
  obtain ⟨x, hx⟩ := h.2 i
  let y : Word D := fun j => if ∃ v ∈ V, v.fst = j then z j else x j
  obtain ⟨b, hb⟩ := h.1 y
  have hn : b ∈ neighbours (touches S) V := by
    by_contra hno
    have hbx : x ∈ cylinder (S b) (a b) := by
      intro j hj
      have hnj : ¬∃ v ∈ V, v.fst = j := by
        rintro ⟨v, hve, rfl⟩
        exact hno (mem_neighbours.mpr ⟨v, hve, hj⟩)
      simpa only [y, ite_eq_right hnj] using hb j hj
    exact hno ((hx b hbx).symm ▸ (mem_neighbours.mpr ⟨q, hq, hi⟩ :
      i ∈ neighbours (touches S) V))
  let t : ↥(neighbours (touches S) V) := ⟨b, hn⟩
  apply hz (f t).fst t rfl
  have hyes : ∃ v ∈ V, v.fst = (f t).fst := ⟨f t, (he t).1, rfl⟩
  simpa only [y, ite_eq_left hyes] using hb (f t).fst (he t).2

theorem slot_bound [Fintype J] (S : I → Finset J) (a : I → Word D)
    (h : Minimal S a) (ha : ∀ j, ∃ i, j ∈ S i) :
    (∑ j, (Fintype.card (D j) - 1)) < Fintype.card I := by
  have hc : (univ : Finset (Slot D)).card = ∑ j, (Fintype.card (D j) - 1) := by
    simp only [Slot, card_univ, Fintype.card_sigma, Fintype.card_fin]
  rw [← hc]
  by_cases hu : (univ : Finset (Slot D)).Nonempty
  · exact (strict_expansion S a h _ hu (fun q _ => ha q.fst)).trans_le (card_le_univ _)
  · obtain ⟨i, -⟩ := h.1 (fun j => Classical.arbitrary _)
    rw [not_nonempty_iff_eq_empty.mp hu, card_empty]
    exact Fintype.card_pos_iff.mpr ⟨i⟩

end Erdos1189
