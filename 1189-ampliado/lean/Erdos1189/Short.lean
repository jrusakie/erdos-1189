import Erdos1189.Expansion

/-!
# An adaptive splitting lemma for listing irreducible covering sets

A family of cylinders covering a finite product has an active
coordinate where all but one of the letters can be represented at a
small total arity. This is the integer split rule in Section 9.
-/

noncomputable section
open scoped Classical
open Finset
namespace Erdos1189

variable {I J : Type*} {D : J → Type*} [Fintype I] [Fintype J]

abbrev Slice (T : ∀ j, Finset (D j)) := ∀ j, ↥(T j)

def hits (T : ∀ j, Finset (D j)) (S : Finset J) (a : Word D) :=
  univ.filter (fun x : Slice T => ∀ j ∈ S, (x j).val = a j)

/-- Unfixing the specified coordinates of a cylinder gives an injection. -/
theorem hits_mul (T : ∀ j, Finset (D j)) (S : Finset J) (a : Word D) :
    (∏ j ∈ S, (T j).card) * (hits T S a).card ≤ Fintype.card (Slice T) := by
  let f : ((∀ j : ↥S, ↥(T j.val)) × ↥(hits T S a)) → Slice T :=
    fun z j => if hj : j ∈ S then z.1 ⟨j, hj⟩ else z.2.val j
  have hf : Function.Injective f := by
    intro x y he
    refine Prod.ext ?_ (Subtype.ext ?_)
    · funext j
      simpa only [f, dite_eq_left j.property] using congrFun he j.val
    · funext j
      by_cases hj : j ∈ S
      · exact Subtype.ext (((mem_filter.mp x.2.property).2 j hj).trans
          ((mem_filter.mp y.2.property).2 j hj).symm)
      · simpa only [f, dite_eq_right hj] using congrFun he j
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_pi] at hc
  simp only [Fintype.card_coe] at hc
  rwa [← prod_coe_sort S (fun j => (T j).card)]

def shortAt (S : I → Finset J) (a : I → Word D) (j : J) : Prop :=
  ∀ T : Finset (D j), 2 ≤ T.card →
    ∃ i, j ∈ S i ∧ a i j ∈ T ∧ T.card ^ (S i).card ≤ Fintype.card I

theorem short_split [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)] (S : I → Finset J) (a : I → Word D)
    (h : ∀ x, ∃ i, x ∈ cylinder (S i) (a i)) (hs : ∀ i, (S i).Nonempty) :
    ∃ j, (∃ i, j ∈ S i) ∧ shortAt S a j := by
  by_contra hb
  have hw (j : J) : ∃ T : Finset (D j), T.Nonempty ∧
      ∀ i, j ∈ S i → a i j ∈ T → Fintype.card I < T.card ^ (S i).card := by
    by_cases hj : ∃ i, j ∈ S i
    · have hnot : ¬ shortAt S a j := fun ht => hb ⟨j, hj, ht⟩
      unfold shortAt at hnot
      push Not at hnot
      obtain ⟨T, ht, he⟩ := hnot
      exact ⟨T, card_pos.mp (by omega), he⟩
    · exact ⟨univ, univ_nonempty, fun i hi => (hj ⟨i, hi⟩).elim⟩
  choose T hn ht using hw
  let H := fun i => hits T (S i) (a i)
  obtain ⟨i₀, -⟩ := h (fun j => Classical.arbitrary _)
  have nonempty : (univ : Finset I).Nonempty := ⟨i₀, mem_univ _⟩
  have hcard : 0 < Fintype.card (Slice T) :=
    Fintype.card_pos_iff.mpr ⟨fun j => ⟨(hn j).choose, (hn j).choose_spec⟩⟩
  have hlt (i : I) : Fintype.card I * (H i).card < Fintype.card (Slice T) := by
    by_cases hi : (H i).Nonempty
    · obtain ⟨x, hx⟩ := hi
      obtain ⟨j, hj, hmin⟩ := exists_min_image (S i) (fun u => (T u).card) (hs i)
      have hm : a i j ∈ T j := ((mem_filter.mp hx).2 j hj) ▸ (x j).property
      have hc : Fintype.card I < ∏ u ∈ S i, (T u).card := by
        refine (ht j i hj hm).trans_le ?_
        rw [← prod_const]
        exact prod_le_prod hmin
      exact (Nat.mul_lt_mul_of_pos_right hc (card_pos.mpr ⟨x, hx⟩)).trans_le
        (hits_mul T (S i) (a i))
    · rw [not_nonempty_iff_eq_empty.mp hi, card_empty, mul_zero]
      exact hcard
  have hall : univ.biUnion H = (univ : Finset (Slice T)) := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := h (fun j => (x j).val)
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have he := card_biUnion_le (s := univ) (t := H)
  rw [hall, card_univ] at he
  have hsum := sum_lt_sum_of_nonempty (g := fun _ => Fintype.card (Slice T))
    nonempty (fun i _ => hlt i)
  rw [← mul_sum, sum_const, card_univ, smul_eq_mul] at hsum
  exact hsum.not_ge (Nat.mul_le_mul_left _ he)

/-- For q letters, the arity budget is the sum of the integer logarithms
in bases 2 through q. -/
def arityBudget (k q : ℕ) := ∑ t ∈ range (q - 1), Nat.log (t + 2) k

omit [Fintype J] in
theorem short_representatives (S : I → Finset J) (a : I → Word D) (j : J)
    (hj : shortAt S a j) (T : Finset (D j)) :
    ∃ B : Finset I, B.card = T.card - 1 ∧
      (∀ i ∈ B, j ∈ S i ∧ a i j ∈ T) ∧ Set.InjOn (fun i => a i j) (↑B) ∧
      ∑ i ∈ B, (S i).card ≤ arityBudget (Fintype.card I) T.card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hc : 2 ≤ T.card
    · obtain ⟨i, hi, hx, hp⟩ := hj T hc
      obtain ⟨B, hb, ha, hinj, hsum⟩ := ih _ (erase_ssubset hx)
      have havoid (b : I) (h : b ∈ B) : a b j ≠ a i j :=
        (mem_erase.mp (ha b h).2).1
      have hni : i ∉ B := fun h => havoid i h rfl
      refine ⟨insert i B, ?_, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hni, hb, card_erase_of_mem hx]
        omega
      · intro b h
        rcases mem_insert.mp h with rfl | h
        · exact ⟨hi, hx⟩
        · exact ⟨(ha b h).1, (mem_erase.mp (ha b h).2).2⟩
      · rw [coe_insert, Set.injOn_insert (show i ∉ (↑B : Set I) from hni)]
        exact ⟨hinj, fun ⟨b, h, he⟩ => havoid b h he⟩
      · rw [sum_insert hni, add_comm]
        apply (Nat.add_le_add hsum (Nat.le_log_of_pow_le hc hp)).trans
        rw [arityBudget, arityBudget, card_erase_of_mem hx]
        have hr : T.card - 1 = T.card - 1 - 1 + 1 := by omega
        conv_rhs => rw [hr, sum_range_succ]
        rw [show T.card - 1 - 1 + 2 = T.card by omega]
    · refine ⟨∅, ?_, by simp, by simp, by simp⟩
      rw [card_empty]
      omega

/-- A split with distinct representatives and a total arity budget. -/
theorem bounded_split [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
    (S : I → Finset J) (a : I → Word D)
    (h : ∀ x, ∃ i, x ∈ cylinder (S i) (a i)) (hs : ∀ i, (S i).Nonempty) :
    ∃ j, (∃ i, j ∈ S i) ∧ ∃ B : Finset I, B.card = Fintype.card (D j) - 1 ∧
      (∀ i ∈ B, j ∈ S i) ∧ Set.InjOn (fun i => a i j) (↑B) ∧
      ∑ i ∈ B, (S i).card ≤ arityBudget (Fintype.card I) (Fintype.card (D j)) := by
  obtain ⟨j, hactive, hj⟩ := short_split S a h hs
  obtain ⟨B, hb, ha, hinj, hsum⟩ := short_representatives S a j hj univ
  rw [card_univ] at hb hsum
  exact ⟨j, hactive, B, hb, fun i h => (ha i h).1, hinj, hsum⟩

end Erdos1189
