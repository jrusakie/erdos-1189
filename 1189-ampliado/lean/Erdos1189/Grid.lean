import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.ModEq

/-! A finite transfer for choosing both the support and the marks.
The algorithm keeps only the support, the union of hits and a price.
The functions quantified in the specification are not stored. -/
namespace Erdos1189.Grid
open Finset

abbrev Choice := ℕ → ℕ
abbrev Options := ℕ → Finset ℕ
abbrev Price := ℕ → ℕ → ℕ
abbrev Mask := Finset ℕ
abbrev State := Mask × Mask × ℕ
abbrev Collection := Finset Mask

def ink (W : Mask) (d a : ℕ) := W.filter (fun z => z % d = a)
def paint (W S : Mask) (a : Choice) := S.biUnion fun d => ink W d (a d)
def bill (c : Price) (S : Mask) (a : Choice) := ∑ d ∈ S, c d (a d)
def record (W : Mask) (c : Price) (S : Mask) (a : Choice) : State :=
  (S, paint W S a, bill c S a)
def put (W : Mask) (c : Price) (d b : ℕ) (s : State) : State :=
  (insert d s.1, ink W d b ∪ s.2.1, c d b + s.2.2)
def legal (K E : ℕ) (s : State) := s.1.card ≤ K ∧ s.2.2 ≤ E
instance (K E : ℕ) (s : State) : Decidable (legal K E s) := by
  unfold legal
  infer_instance

def rows (W : Mask) (O : Options) (c : Price) (K E : ℕ) : List ℕ → Finset State
  | [] => {(∅, ∅, 0)}
  | d :: l =>
    let R := rows W O c K E l
    R ∪ R.biUnion (fun s => (((O d).image (fun b => put W c d b s)).filter (legal K E)))

def table (W U : Mask) (O : Options) (c : Price) (K E : ℕ) :=
  rows W O c K E (U.sort (· ≤ ·))

theorem record_congr {W S : Mask} {c : Price} {a b : Choice}
    (h : ∀ i ∈ S, a i = b i) : record W c S a = record W c S b := by
  have hp : paint W S a = paint W S b := by
    ext x
    simp only [paint, mem_biUnion]
    exact exists_congr fun d => and_congr_right fun hd => by rw [h d hd]
  have hb : bill c S a = bill c S b :=
    sum_congr rfl fun d hd => by rw [h d hd]
  rw [record, record, hp, hb]

theorem record_insert (W : Mask) (c : Price) {S : Mask} (a : Choice)
    {d : ℕ} (h : d ∉ S) :
    record W c (insert d S) a = put W c d (a d) (record W c S a) := by
  simp only [record, put, paint, bill, biUnion_insert, sum_insert h]

def Realizes (W U : Mask) (O : Options) (c : Price) (K E : ℕ) (s : State) : Prop :=
  legal K E s ∧ s.1 ⊆ U ∧ ∃ a : Choice, (∀ d ∈ s.1, a d ∈ O d) ∧ s = record W c s.1 a

theorem mem_rows (W : Mask) (O : Options) (c : Price) (K E : ℕ)
    (l : List ℕ) (hl : l.Nodup) (s : State) :
    s ∈ rows W O c K E l ↔ Realizes W l.toFinset O c K E s := by
  induction l generalizing s with
  | nil =>
    simp only [rows, mem_singleton, List.toFinset_nil]
    constructor
    · rintro rfl
      refine ⟨⟨Nat.zero_le _,Nat.zero_le _⟩, Subset.rfl, fun _ => 0, ?_, ?_⟩ <;>
        simp [record,paint,bill]
    · rintro ⟨_,hs,a,_,he⟩
      have hh := subset_empty.mp hs
      rw [he,hh]
      simp [record,paint,bill]
  | cons d l ih =>
    obtain ⟨hd,hh⟩ := List.nodup_cons.mp hl
    have nd : d ∉ l.toFinset := by simpa using hd
    simp only [rows, List.toFinset_cons, mem_union, mem_biUnion, mem_filter, mem_image, ih hh]
    constructor
    · rintro (⟨ok,sub,h⟩ | ⟨t,⟨_,sub,a,ha,he⟩,⟨b,hb,rfl⟩,ok⟩)
      · exact ⟨ok,sub.trans (subset_insert _ _),h⟩
      · have ns : d ∉ t.1 := fun h => nd (sub h)
        let f := Function.update a d b
        have fd : f d = b := by simp [f]
        have ft (i) (hi : i ∈ t.1) : f i = a i :=
          Function.update_of_ne (by rintro rfl; contradiction) _ _
        refine ⟨ok, insert_subset_insert d sub, f, ?_, ?_⟩
        · intro i hi
          rcases mem_insert.mp hi with rfl|hin
          · rwa [fd]
          · rw [ft i hin]
            exact ha i hin
        · change put W c d b t = record W c (insert d t.1) f
          rw [record_insert W c f ns,fd,record_congr ft,← he]
    · rintro ⟨ok,sub,a,ha,he⟩
      by_cases ds : d ∈ s.1
      · right
        let V := s.1.erase d
        have vn : d ∉ V := notMem_erase _ _
        have ve : insert d V = s.1 := insert_erase ds
        have vs : V ⊆ l.toFinset := by
          intro i hi
          exact (mem_insert.mp (sub (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
        have mt : legal K E (record W c V a) := by
          refine ⟨(card_le_card (erase_subset _ _)).trans ok.1,?_⟩
          have eq : bill c s.1 a = s.2.2 := congrArg (fun z : State => z.2.2) he.symm
          change bill c V a ≤ E
          exact (sum_le_sum_of_subset (erase_subset d s.1)).trans (eq.le.trans ok.2)
        refine ⟨record W c V a,⟨mt,vs,a,fun i hi => ha i (mem_erase.mp hi).2,rfl⟩,
          ⟨a d,ha d ds,?_⟩,ok⟩
        rw [← record_insert W c a vn,ve,← he]
      · left
        refine ⟨ok,fun i hi => ?_,a,ha,he⟩
        exact (mem_insert.mp (sub hi)).resolve_left (by rintro rfl; contradiction)

theorem mem_table {W U : Mask} {O : Options} {c : Price} {K E : ℕ} {s : State} :
    s ∈ table W U O c K E ↔ Realizes W U O c K E s := by
  rw [table, mem_rows _ _ _ _ _ _ (sort_nodup _ _), sort_toFinset]

theorem mem_paint {W S : Mask} {a : Choice} {z : ℕ} :
    z ∈ paint W S a ↔ z ∈ W ∧ ∃ d ∈ S, z % d = a d := by
  simp only [paint, mem_biUnion, ink, mem_filter]
  constructor
  · rintro ⟨d,hd,hz,he⟩
    exact ⟨hz,d,hd,he⟩
  · rintro ⟨hz,d,hd,he⟩
    exact ⟨d,hd,hz,he⟩
end Erdos1189.Grid
