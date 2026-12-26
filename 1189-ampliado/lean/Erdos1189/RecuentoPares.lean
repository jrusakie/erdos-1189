import Erdos1189.ExtensionPares
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset Function
namespace RecuentoPares
variable {I : Type} [DecidableEq I] [Fintype I]
variable {A : I → Type} [∀ i, Fintype (A i)]
variable [∀ i, DecidableEq (A i)]
variable (B : ∀ i j, Finset (A i × A j))

noncomputable def good (s : Finset I) : Finset (∀ i, A i) := by
  classical
  exact univ.filter fun x => ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (x i,x j) ∉ B i j

theorem mem_good {s : Finset I} {x : ∀ i, A i} :
    x ∈ good B s ↔ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (x i,x j) ∉ B i j := by
  classical
  simp [good]

theorem bound (s : Finset I) (i j : I) (hi : i ∉ s) (hj : j ∈ s) :
    ((good B s).filter (fun x : ∀ i, A i => (x i,x j) ∈ B i j)).card *
      Fintype.card (A i × A j) ≤ (B i j).card * (good B (s.erase j)).card := by
  classical
  have hij : i ≠ j := by rintro rfl; contradiction
  let f := fun z : (∀ i, A i) × (A i × A j) =>
    ((z.1 i,z.1 j),update (update z.1 i z.2.1) j z.2.2)
  rw [← card_univ, ← card_product, ← card_product]
  apply card_le_card_of_injOn f
  · rintro ⟨x,a,b⟩ hz
    obtain ⟨hx,hb⟩ := mem_filter.mp (mem_product.mp hz).1
    refine mem_product.mpr ⟨hb,(mem_good B).mpr ?_⟩
    intro k hk l hl hkl
    obtain ⟨hkj,hks⟩ := mem_erase.mp hk
    obtain ⟨hlj,hls⟩ := mem_erase.mp hl
    have hki : k ≠ i := by rintro rfl; contradiction
    have hli : l ≠ i := by rintro rfl; contradiction
    simpa [f,update_of_ne,hkj,hlj,hki,hli] using
      (mem_good B).mp hx k hks l hls hkl
  · rintro ⟨x,a,b⟩ _ ⟨y,c,d⟩ _ eq
    simp only [f,Prod.mk.injEq] at eq
    have ha := congrFun eq.2 i
    have hb := congrFun eq.2 j
    simp [hij] at ha hb
    have hxy : x = y := by
      funext k
      by_cases ki : k = i
      · subst k; exact eq.1.1
      by_cases kj : k = j
      · subst k; exact eq.1.2
      simpa [ki,kj] using congrFun eq.2 k
    simp [hxy,ha,hb]

variable [∀ i, Nonempty (A i)]
theorem avoid
    (sym : ∀ i j a b, (a,b) ∈ B i j → (b,a) ∈ B j i)
    (budget : ∀ (s : Finset I) i, i ∉ s →
      4 * (∑ j ∈ s, ((B i j).card : ℚ) / Fintype.card (A i × A j)) ≤ 1) :
    ∃ x : ∀ i, A i, ∀ i j, i ≠ j → (x i,x j) ∉ B i j := by
  classical
  let N : ℚ := Fintype.card (∀ i, A i)
  have hn : 0 < N := by unfold N; positivity
  let F := fun s => ((good B s).card : ℚ) / N
  let w := fun i j => ((B i j).card : ℚ) / Fintype.card (A i × A j)
  have base : F ∅ = 1 := by
    have e : good B ∅ = univ := by ext; simp [mem_good]
    unfold F
    rw [e,card_univ]
    exact div_self hn.ne'
  have step : ∀ (s : Finset I) i, i ∉ s →
      F s - (∑ j ∈ s, w i j * F (s.erase j)) ≤ F (insert i s) := by
    intro s i hi
    let E := fun j => (good B s).filter (fun x : ∀ i, A i => (x i,x j) ∈ B i j)
    have sub : good B s ⊆ good B (insert i s) ∪ s.biUnion E := by
      intro x hx
      by_cases h : x ∈ s.biUnion E
      · exact mem_union_right _ h
      have nb (j) (hj : j ∈ s) : (x i,x j) ∉ B i j :=
        fun he => h (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hx,he⟩⟩)
      apply mem_union_left
      apply (mem_good B).mpr
      intro a ha b hb ab
      rcases mem_insert.mp ha with rfl|has <;> rcases mem_insert.mp hb with rfl|hbs
      · exact (ab rfl).elim
      · exact nb b hbs
      · exact fun he => nb a has (sym _ _ _ _ he)
      · exact (mem_good B).mp hx a has b hbs ab
    have cnt : (good B s).card ≤ (good B (insert i s)).card + ∑ j ∈ s, (E j).card :=
      (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le) _))
    have cq : ((good B s).card : ℚ) ≤ (good B (insert i s)).card + ∑ j ∈ s, ((E j).card : ℚ) := by
      exact_mod_cast cnt
    rw [sub_le_iff_le_add]
    refine le_trans (div_le_div_of_nonneg_right cq hn.le) ?_
    rw [add_div, div_eq_mul_inv, div_eq_mul_inv, sum_mul]
    rw [← div_eq_mul_inv]
    refine add_le_add le_rfl (sum_le_sum ?_)
    intro j hj
    have hp : (0 : ℚ) < Fintype.card (A i × A j) := by positivity
    unfold F w
    field_simp
    exact_mod_cast bound B s i j hi hj
  have pos := (ExtensionPares.extend F w base (by intros; unfold w; positivity) budget step univ).1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (good B univ).card by
    by_contra! hh
    simp [F,N,Nat.eq_zero_of_le_zero hh] at pos)
  exact ⟨x,fun i j => (mem_good B).mp hx i (mem_univ i) j (mem_univ j)⟩
end RecuentoPares
