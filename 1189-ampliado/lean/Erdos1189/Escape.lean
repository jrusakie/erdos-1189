import Erdos1189.RecuentoPares
import Erdos1189.Ensamblar
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Avoiding the entire bipartite array after fixing two targets. -/
namespace Erdos1189.Binary
open Finset
abbrev Letters := Finset ℕ
abbrev Pairs := Finset (ℕ × ℕ)

theorem sparse {I : Type} [Fintype I] (S : I → Letters) (B : I → I → Pairs)
    (R b : ℕ) (pos : 0 < R) (size : ∀ i, R ≤ (S i).card)
    (sym : ∀ i j x y, (x,y) ∈ B i j → (y,x) ∈ B j i)
    (small : ∀ i j, (B i j).card ≤ b) (budget : 4 * Fintype.card I * b ≤ R * R) :
    ∃ x : I → ℕ, (∀ i, x i ∈ S i) ∧ ∀ i j, i ≠ j → (x i,x j) ∉ B i j := by
  classical
  let A (i) := ↥(S i)
  let _ : ∀ i, Nonempty (A i) := fun i =>
    let ⟨x,hx⟩ := card_pos.mp (pos.trans_le (size i))
    ⟨⟨x,hx⟩⟩
  let F (i j) : Finset (A i × A j) :=
    univ.filter fun p => (p.1.val,p.2.val) ∈ B i j
  have sm (i j) : (F i j).card ≤ b := by
    refine le_trans ?_ (small i j)
    apply card_le_card_of_injOn (fun p => (p.1.val,p.2.val))
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun _ _ _ _ h => Prod.ext (Subtype.ext (Prod.mk.inj h).1)
        (Subtype.ext (Prod.mk.inj h).2)
  have bd (s : Finset I) (i : I) (_ : i ∉ s) :
      4 * (∑ j ∈ s, ((F i j).card : ℚ) / Fintype.card (A i × A j)) ≤ 1 := by
    have le (j) : R * R ≤ Fintype.card (A i × A j) := by
      simp only [Fintype.card_prod,A,Fintype.card_coe]
      exact Nat.mul_le_mul (size i) (size j)
    have hpos : (0 : ℚ) < R*R := by positivity
    have cmp (j) (_ : j ∈ s) :
        ((F i j).card : ℚ) / Fintype.card (A i × A j) ≤ (b : ℚ) / (R*R) :=
      div_le_div₀ (by positivity) (by exact_mod_cast sm i j)
        hpos (by exact_mod_cast le j)
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum cmp) (by norm_num : (0:ℚ) ≤ 4)) ?_
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,← mul_div_assoc,← mul_assoc,div_le_iff₀ hpos,one_mul]
    exact_mod_cast (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 4 (card_le_univ s))).trans budget
  obtain ⟨x,hx⟩ := RecuentoPares.avoid F
    (by intro i j a b h; exact mem_filter.mpr ⟨mem_univ _,sym i j _ _ (mem_filter.mp h).2⟩) bd
  exact ⟨fun i => (x i).val,fun i => (x i).property,
    fun i j he h => hx i j he (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

variable {I J : Type} [Fintype I] [Fintype J]

def both (B : I → J → Pairs) : I ⊕ J → I ⊕ J → Pairs
  | .inl i, .inr j => B i j
  | .inr j, .inl i => (B i j).image Prod.swap
  | _, _ => ∅

theorem bipartite (X : I → Letters) (Y : J → Letters) (B : I → J → Pairs)
    (R b : ℕ) (pos : 0 < R) (lx : ∀ i, R ≤ (X i).card) (ly : ∀ j, R ≤ (Y j).card)
    (small : ∀ i j, (B i j).card ≤ b)
    (budget : 4 * (Fintype.card I + Fintype.card J) * b ≤ R * R) :
    ∃ x : I → ℕ, ∃ y : J → ℕ, (∀ i, x i ∈ X i) ∧
      (∀ j, y j ∈ Y j) ∧ ∀ i j, (x i,y j) ∉ B i j := by
  classical
  have sy : ∀ i j a b, (a,b) ∈ both B i j → (b,a) ∈ both B j i := by
    rintro (i|i) (j|j) a b h
    · simp [both] at h
    · exact mem_image.mpr ⟨(a,b),h,rfl⟩
    · obtain ⟨p,hp,e⟩ := mem_image.mp h
      have hh := congrArg Prod.swap e
      rw [Prod.swap_swap] at hh
      rw [hh] at hp
      exact hp
    · simp [both] at h
  have sb : ∀ i j, (both B i j).card ≤ b := by
    rintro (i|i) (j|j)
    · simp [both]
    · exact small i j
    · exact card_image_le.trans (small j i)
    · simp [both]
  obtain ⟨z,hz,h⟩ := sparse (Sum.elim X Y) (both B) R b pos
    (by rintro (i|j); exact lx i; exact ly j) sy sb (by rwa [Fintype.card_sum])
  exact ⟨fun i => z (.inl i),fun j => z (.inr j),fun i => hz (.inl i),
    fun j => hz (.inr j),fun i j => h (.inl i) (.inr j) (by simp)⟩

theorem escape (X : I → Letters) (Y : J → Letters) (B : I → J → Pairs)
    (i : I) (j : J) (R b : ℕ) (pos : 0 < R)
    (lx : ∀ u, u ≠ i → R+b ≤ (X u).card) (ly : ∀ v, v ≠ j → R+b ≤ (Y v).card)
    (small : ∀ u v, (B u v).card ≤ b)
    (budget : 4 * (Fintype.card I + Fintype.card J) * b ≤ R * R)
    (over : (B i j).card < (X i).card * (Y j).card) :
    ∃ x : I → ℕ, ∃ y : J → ℕ, (∀ u, x u ∈ X u) ∧
      (∀ v, y v ∈ Y v) ∧ ∀ u v, (x u,y v) ∉ B u v := by
  classical
  obtain ⟨⟨a,c⟩,ht,free⟩ := exists_mem_notMem_of_card_lt_card
    (show (B i j).card < (X i ×ˢ Y j).card by rwa [card_product])
  let A u := if u = i then range R else X u \ (B u j).image Prod.fst
  let C v := if v = j then range R else Y v \ (B i v).image Prod.snd
  have ha (u) : R ≤ (A u).card := by
    by_cases h : u = i
    · simp [A,h]
    · simp only [A,ite_eq_right h]
      have h₁ := (show ((B u j).image Prod.fst).card ≤ b from card_image_le.trans (small u j))
      have h₂ := lx u h
      have h₃ := le_card_sdiff ((B u j).image Prod.fst) (X u)
      omega
  have hc (v) : R ≤ (C v).card := by
    by_cases h : v = j
    · simp [C,h]
    · simp only [C,ite_eq_right h]
      have h₁ := (show ((B i v).image Prod.snd).card ≤ b from card_image_le.trans (small i v))
      have h₂ := ly v h
      have h₃ := le_card_sdiff ((B i v).image Prod.snd) (Y v)
      omega
  obtain ⟨x,y,hx,hy,good⟩ := bipartite A C B R b pos ha hc small budget
  refine ⟨fun u => if u = i then a else x u,fun v => if v = j then c else y v,?_,?_,?_⟩
  · intro u
    dsimp only
    split
    · subst u; exact (mem_product.mp ht).1
    · exact (mem_sdiff.mp (show x u ∈ X u \ (B u j).image Prod.fst from by simpa [A,‹u ≠ i›] using hx u)).1
  · intro v
    dsimp only
    split
    · subst v; exact (mem_product.mp ht).2
    · exact (mem_sdiff.mp (show y v ∈ Y v \ (B i v).image Prod.snd from by simpa [C,‹v ≠ j›] using hy v)).1
  · intro u v
    dsimp only
    split <;> split
    · subst u; subst v; exact free
    · subst u
      have h : y v ∈ Y v \ (B i v).image Prod.snd := by simpa [C,‹v ≠ j›] using hy v
      exact fun he => (mem_sdiff.mp h).2 (mem_image.mpr ⟨_,he,rfl⟩)
    · subst v
      have h : x u ∈ X u \ (B u j).image Prod.fst := by simpa [A,‹u ≠ i›] using hx u
      exact fun he => (mem_sdiff.mp h).2 (mem_image.mpr ⟨_,he,rfl⟩)
    · exact good u v
end Erdos1189.Binary
