import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

namespace Aislar
open Finset
variable {I A X : Type} [DecidableEq I] [DecidableEq A] [DecidableEq X]

-- Bans on (selector letter, payload letter) after an arbitrary reassignment.
def lost (b : Finset (A × X)) (a : A) (s : Finset X) :=
  s.filter (fun x => (a,x) ∈ b)

theorem load (b : Finset (A × X)) (a : A) (s : Finset X) :
    (lost b a s).card ≤ b.card := by
  apply card_le_card_of_injOn (fun x => (a,x)) _ (by intro x _ y _ h; exact (Prod.mk.inj h).2)
  intro x hx
  exact (mem_filter.mp hx).2

theorem heavy (b : Finset (A × X)) (s : Finset X) (c : Finset A)
    (budget : b.card ≤ s.card) :
    (c.filter (fun a => s.card < 2*(lost b a s).card)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha d hd
  by_contra h
  let f (z : A) := (lost b z s).image (fun x => (z,x))
  have sub (z : A) : f z ⊆ b := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hx).2
  have dis : Disjoint (f a) (f d) := by
    apply disjoint_left.mpr
    intro w hw hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    obtain ⟨y,_,he⟩ := mem_image.mp hv
    exact h (Prod.mk.inj he.symm).1
  have le := card_le_card (union_subset (sub a) (sub d))
  rw [card_union_of_disjoint dis] at le
  have eq (z : A) : (f z).card = (lost b z s).card :=
    card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).2)
  rw [eq,eq] at le
  have := (mem_filter.mp ha).2
  have := (mem_filter.mp hd).2
  omega

-- H consists of all indices except possibly the target. For a deleted
-- parent unit, child unit or link one can afford H = all indices.
theorem isolate (H : Finset I) (c links : Finset A)
    (s : I → Finset X) (b : I → Finset (A × X)) (d : I → ℕ)
    (budget : ∀ i, (b i).card + d i ≤ (s i).card)
    (room : H.card + links.card < c.card) :
    ∃ a ∈ c, a ∉ links ∧
      (∀ i, d i ≤ (s i \ lost (b i) a (s i)).card) ∧
      (∀ i ∈ H, (s i).card ≤ 2*(s i \ lost (b i) a (s i)).card) := by
  let bad (i : I) := c.filter (fun a => (s i).card < 2*(lost (b i) a (s i)).card)
  have size : (H.biUnion bad).card ≤ H.card := by
    clear room
    induction H using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [biUnion_insert,card_insert_of_notMem hi]
      have h : (bad i).card ≤ 1 := heavy _ _ _ (by have := budget i; omega)
      exact le_trans (card_union_le _ _) (by omega)
  obtain ⟨a,ha,h⟩ := exists_mem_notMem_of_card_lt_card
    (show (H.biUnion bad ∪ links).card < c.card from
      lt_of_le_of_lt (card_union_le _ _) (by omega))
  have eq (i : I) : (s i \ lost (b i) a (s i)).card =
      (s i).card - (lost (b i) a (s i)).card :=
    card_sdiff_of_subset (filter_subset _ _)
  refine ⟨a,ha,fun z => h (mem_union_right _ z),?_,?_⟩
  · intro i
    rw [eq]
    have := load (b i) a (s i)
    have := budget i
    omega
  · intro i hi
    have hm : a ∉ bad i := fun z => h (mem_union_left _ (mem_biUnion.mpr ⟨i,hi,z⟩))
    simp [bad,ha] at hm
    rw [eq]
    omega
end Aislar
