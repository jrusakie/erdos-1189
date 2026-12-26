import Erdos1189.FbSplit
import Mathlib.Data.Fintype.BigOperators

/-! Finite assignment families for the fixed-list scan. The default off the
specified set makes extension injective, so each product counts the marks on
its domain exactly once. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

section
variable {α β : Type} [Inhabited β] {I : Finset α} {A : α → Finset β} {u : α → β}

private def pad (I : Finset α) (u : ↥I → β) (i : α) : β :=
  if hi : i ∈ I then u ⟨i,hi⟩ else default

def cube (I : Finset α) (A : α → Finset β) : Finset (α → β) :=
  (Fintype.piFinset (fun i : ↥I => A i.val)).image (pad I)

private theorem pad_inj (I : Finset α) : Function.Injective (pad (β:=β) I) := by
  intro u v e
  funext i
  simpa [pad,i.property] using congrFun e i.val

theorem cube_card (I : Finset α) (A : α → Finset β) :
    (cube I A).card = ∏ i ∈ I, (A i).card := by
  rw [cube,card_image_of_injective _ (pad_inj _),Fintype.card_piFinset]
  exact prod_coe_sort I (fun i => (A i).card)

theorem cube_on (h : u ∈ cube I A) : ∀ i ∈ I, u i ∈ A i := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  intro i hi
  simpa [pad,hi] using Fintype.mem_piFinset.mp hv ⟨i,hi⟩

def narrow (I : Finset α) (u : α → β) := pad I (fun i => u i.val)

theorem narrow_on (u : α → β) {i : α} (hi : i ∈ I) : narrow I u i = u i := by
  simp [narrow,pad,hi]

theorem narrow_mem (h : ∀ i ∈ I, u i ∈ A i) : narrow I u ∈ cube I A :=
  mem_image.mpr ⟨fun i => u i.val, Fintype.mem_piFinset.mpr fun i => h _ i.property, rfl⟩

end

def allMarks (D : Mask) : Finset Grid.Choice := cube D range

theorem allMarks_card (D : Mask) : (allMarks D).card = ∏ d ∈ D, d := by
  simp only [allMarks, cube_card, card_range]

def centerKeys (k : ℕ) (D : Mask) := cube (pieces k D) (fun i => range i.1)

def slips (k : ℕ) (D : Mask) (i : Piece) :=
  (range (2*(threshold k - 1)+1)).biUnion fun t => (block k D i).powersetCard t

def errors (k : ℕ) (D : Mask) := cube (pieces k D) (slips k D)

def letters (k : ℕ) (c : Piece → ℕ) (e : Piece → Mask) (d : ℕ) :=
  (range d).filter fun a => (a % (tag k d).1 ≠ c (tag k d) ↔ d ∈ e (tag k d))

def batch (k : ℕ) (D : Mask) (c : Piece → ℕ) (e : Piece → Mask) :=
  cube D (letters k c e)

def parts (k : ℕ) (D : Mask) (i : Piece) :=
  (block k D i).powerset.filter fun P =>
    threshold k ≤ P.card ∧ threshold k ≤ (block k D i \ P).card

def centerVisits (k : ℕ) (D : Mask) :=
  ∑ c ∈ centerKeys k D, ∑ e ∈ errors k D, (batch k D c e).card

def forkVisits (k : ℕ) (D : Mask) :=
  ∑ i ∈ pieces k D, ∑ _r ∈ range (i.1+1), ∑ P ∈ parts k D i,
    (allMarks (D \ block k D i)).card *
      (1 + (allMarks P).card + (allMarks (block k D i \ P)).card)

theorem mem_slips {k : ℕ} {D E : Mask} {i : Piece} :
    E ∈ slips k D i ↔ E ⊆ block k D i ∧ E.card ≤ 2*(threshold k - 1) := by
  constructor
  · intro h
    obtain ⟨t,ht,he⟩ := mem_biUnion.mp h
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp he
    exact ⟨sub,eq.symm ▸ Nat.le_of_lt_succ (mem_range.mp ht)⟩
  rintro ⟨sub,cap⟩
  exact mem_biUnion.mpr ⟨E.card,mem_range.mpr (Nat.lt_succ_iff.mpr cap),
    mem_powersetCard.mpr ⟨sub,rfl⟩⟩

theorem mem_parts {k : ℕ} {D P : Mask} {i : Piece} :
    P ∈ parts k D i ↔ P ⊆ block k D i ∧ threshold k ≤ P.card ∧
      threshold k ≤ (block k D i \ P).card := by
  simp only [parts, mem_filter, mem_powerset]

theorem slips_sub {k : ℕ} {D : Mask} {i : Piece} :
    slips k D i ⊆ (block k D i).powerset :=
  fun _ h => mem_powerset.mpr (mem_slips.mp h).1

theorem letters_card_le (k : ℕ) (c : Piece → ℕ) (e : Piece → Mask) (d : ℕ) :
    (letters k c e d).card ≤ d :=
  (card_filter_le ..).trans (card_range _).le

private theorem residue_bound {A : Mask} {d p r : ℕ} (hp : 0 < p) (dv : p ∣ d)
    (low : ∀ a ∈ A, a < d) (res : ∀ a ∈ A, a % p = r) : A.card ≤ d / p := by
  conv_rhs => rw [← card_range (d/p)]
  apply card_le_card_of_injOn (fun a => a / p)
  · intro a ha
    rw [mem_coe,mem_range,Nat.div_lt_iff_lt_mul hp,Nat.div_mul_cancel dv]
    exact low _ ha
  · intro a ha b hb eq
    have g := Nat.mod_add_div a p
    change a / p = b / p at eq
    rw [res _ ha, ← res _ hb,eq,Nat.mod_add_div] at g
    exact g.symm

theorem letters_card_div {k : ℕ} {c : Piece → ℕ} {e : Piece → Mask} {d : ℕ}
    (h : d ∉ e (tag k d)) : (letters k c e d).card ≤ d / (tag k d).1 := by
  have hd : d ∈ block k {d} (tag k d) := mem_filter.mpr ⟨mem_singleton_self _, rfl⟩
  have hi : tag k d ∈ pieces k {d} := mem_image_of_mem _ (mem_singleton_self _)
  have hp := pieces_pos hi
  have hd := pieces_dvd hd
  refine residue_bound (r := c (tag k d)) hp hd (fun _ ha => mem_range.mp (mem_filter.mp ha).1) ?_
  intro a ha
  by_contra ne
  exact h ((mem_filter.mp ha).2.mp ne)

end
end Erdos1189.Fixed
