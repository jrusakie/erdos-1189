import Erdos1189.DcLetters
import Mathlib.Data.Fintype.BigOperators

/-! A finite box of total functions, with a default value off the specified set. -/
namespace Erdos1189.Dense.Dc
open Finset
open scoped Classical
noncomputable section

variable {α β : Type} [Inhabited β] {I : Finset α} {A : α → Finset β} {u v : α → β}

def spread (I : Finset α) (u : ↥I → β) (i : α) : β :=
  if hi : i ∈ I then u ⟨i,hi⟩ else default

def box (I : Finset α) (A : α → Finset β) : Finset (α → β) :=
  (Fintype.piFinset (fun i : ↥I => A i.val)).image (spread I)

theorem spread_inj (I : Finset α) : Function.Injective (spread (β:=β) I) := by
  intro u v e
  funext i
  simpa [spread,i.property] using congrFun e i.val

@[simp] theorem box_card (I : Finset α) (A : α → Finset β) :
    (box I A).card = ∏ i ∈ I, (A i).card := by
  rw [box,card_image_of_injective _ (spread_inj _),Fintype.card_piFinset]
  exact prod_coe_sort I (fun i => (A i).card)

theorem box_mem : u ∈ box I A ↔
    (∀ i ∈ I, u i ∈ A i) ∧ (∀ i ∉ I, u i = default) := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    refine ⟨fun i hi => ?_,fun i hi => by simp [spread,hi]⟩
    simpa [spread,hi] using Fintype.mem_piFinset.mp hy ⟨i,hi⟩
  rintro ⟨a,b⟩
  refine mem_image.mpr ⟨fun i => u i.val,Fintype.mem_piFinset.mpr fun i => a _ i.property,?_⟩
  funext i
  by_cases hi : i ∈ I
  · simp [spread,hi]
  simp [spread,hi,b i hi]

theorem box_on (h : u ∈ box I A) : ∀ i ∈ I, u i ∈ A i := (box_mem.mp h).1

theorem box_off (h : u ∈ box I A) : ∀ i ∉ I, u i = default := (box_mem.mp h).2

theorem box_ext (hu : u ∈ box I A) (hv : v ∈ box I A)
    (e : ∀ i ∈ I, u i = v i) : u = v := by
  funext i
  by_cases hi : i ∈ I
  · exact e i hi
  exact (box_off hu i hi).trans (box_off hv i hi).symm

theorem box_nonempty (h : ∀ i ∈ I, (A i).Nonempty) : (box I A).Nonempty :=
  (Fintype.piFinset_nonempty.mpr (fun i : ↥I => h _ i.property)).image (spread I)

def cutWord (S : Scope) (x : Word) (p : ℕ) := if p ∈ S then x p else 0
def overlay (S : Scope) (x y : Word) (p : ℕ) := if p ∈ S then x p else y p

variable {S T : Scope} {H : ℕ → Scope} {x y z : Word}

theorem cutWord_on (S : Scope) (x : Word) : Match S (cutWord S x) x := by
  intro p hp
  simp [cutWord,hp]

theorem cutWord_mem (h : ∀ p ∈ S, x p ∈ H p) : cutWord S x ∈ box S H := by
  refine box_mem.mpr ⟨fun p hp => ?_,fun p hp => ?_⟩
  · rw [cutWord_on S x p hp]
    exact h p hp
  simp [cutWord,hp]

theorem cutWord_eq (h : Match S x y) : cutWord S x = cutWord S y := by
  funext p
  by_cases hp : p ∈ S
  · simp [cutWord,hp,h p hp]
  simp [cutWord,hp]

theorem overlay_on (S : Scope) (x y : Word) : Match S (overlay S x y) x := by
  intro p hp
  simp [overlay,hp]

theorem overlay_off (h : Disjoint T S) (x y : Word) : Match T (overlay S x y) y := by
  intro p hp
  simp [overlay,disjoint_left.mp h hp]

theorem overlay_mem (h : S ⊆ T) (hx : x ∈ box S H) (hy : y ∈ box T H) :
    overlay S x y ∈ box T H := by
  refine box_mem.mpr ⟨fun p hp => ?_, fun p hp => ?_⟩
  · by_cases hs : p ∈ S
    · simpa [overlay,hs] using box_on hx p hs
    simpa [overlay,hs] using box_on hy p hp
  simp [overlay,mt (@h p) hp,box_off hy p hp]

theorem box_lt_word (a : ∀ p ∈ S, ∀ b ∈ H p, b < p) (h : x ∈ box S H) : Valid x := by
  intro p hp
  by_cases hs : p ∈ S
  · exact a p hs _ (box_on h p hs)
  rw [box_off h p hs]
  exact hp

theorem valid_overlay (a : ∀ p ∈ S, x p < p) (h : Valid y) : Valid (overlay S x y) := by
  intro p hp
  by_cases hs : p ∈ S
  · simpa [overlay,hs] using a p hs
  simpa [overlay,hs] using h p hp

theorem box_count_covered {B : Finset Word} (h : B ⊆ box S H) {L : Ink}
    (k : ∀ x ∈ B, ∃ y ∈ L, Match S x y) : B.card ≤ L.card := by
  have sub : B ⊆ (L.map (cutWord S)).toFinset := by
    intro x hx
    obtain ⟨y,hy,e⟩ := k x hx
    have eq : cutWord S y = x := by
      rw [← cutWord_eq e]
      exact box_ext (cutWord_mem (box_on (h hx))) (h hx) (cutWord_on _ _)
    exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨y,hy,eq⟩)
  simpa using (card_le_card sub).trans (Multiset.toFinset_card_le _)

end
end Erdos1189.Dense.Dc
