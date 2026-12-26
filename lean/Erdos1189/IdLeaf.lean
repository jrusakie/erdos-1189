import Erdos1189.IdVotes

namespace Erdos1189.Rapid
open Finset Incidence

variable {I J Y : Type} [DecidableEq I] [DecidableEq J] [DecidableEq Y]
    {D : J → Finset ℕ} {S : I → Finset J} {U W : Finset J} {A B R : Finset I}
    {F : Finset Y} {T : Y → Finset I} {V : Finset Y}

/-! Estimate both products before generating any words.
Choosing a largest saving is optional. We keep all cheapest
ties to avoid any ordering assumption on the row index type. -/

def mass (D : J → Finset ℕ) (S : I → Finset J) (U W : Finset J) (A : Finset I) :=
  (∏ j ∈ U, (D j).card) *
  (∏ r ∈ sites S U (A \ repeated S U W A), (D r.2).card)

def allowed (D : J → Finset ℕ) (n : ℕ) (S : I → Finset J) (U : Finset J) (A : Finset I) :=
  let Z := insert ∅ (A.image (fun i => S i ∩ U))
  let m := Z.image fun W => mass D S U W A
  let r := m.min' (show m.Nonempty from Nonempty.image (insert_nonempty _ _) _)
  Z.filter fun W => mass D S U W A ≤ n ∧ mass D S U W A = r

def leaf (D : J → Finset ℕ) (F : Finset Y) (n : ℕ) : Batch J Y :=
  fun S U A T =>
    let Z := allowed D n S U A
    if Z.Nonempty then some (Z.biUnion fun W => tally D F S U W A T) else none

variable {n : ℕ}

theorem allowed_sub (h : W ∈ allowed D n S U A) : W ⊆ U := by
  rcases mem_insert.mp (mem_filter.mp h).1 with rfl|e
  · exact empty_subset _
  obtain ⟨_,_,rfl⟩ := mem_image.mp e
  exact inter_subset_right

theorem allowed_bound (d : ∀ j, (D j).Nonempty) (h : W ∈ allowed D n S U A) :
    (Ic.words D U).card * (texts D S U (A \ repeated S U W A)).card ≤ n := by
  rw [Ic.words_card,texts,card_pi]
  apply le_trans _ (mem_filter.mp h).2.1
  unfold mass
  apply Nat.mul_le_mul_left
  apply prod_le_prod
  intro r _
  unfold palette
  split
  · rw [card_singleton]
    exact card_pos.mpr (d _)
  · exact le_rfl

theorem leaf_exact (d : ∀ j, (D j).Nonempty) (F : Finset Y) (n : ℕ) :
    Exact D F (leaf D F n) := by
  intro I _ S U A T t V h y
  simp only [leaf] at h
  split at h
  next v =>
    cases Option.some.inj h
    rw [mem_biUnion]
    constructor
    · rintro ⟨W,a,w⟩
      exact (tally_iff d (allowed_sub a) t y).mp w
    · intro w
      obtain ⟨W,a⟩ := v
      exact ⟨W,a,(tally_iff d (allowed_sub a) t y).mpr w⟩
  · contradiction

end Erdos1189.Rapid
