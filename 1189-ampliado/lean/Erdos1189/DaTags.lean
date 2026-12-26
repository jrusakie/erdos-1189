import Erdos1189.DaInitial
import Erdos1189.DaLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

def supplyTags (l : ℕ) (f : ℕ → Scope) (n b : ℕ) : Prop :=
  ∀ H : ℕ, n^50 ≤ H → (1 - 1/(4*(b:ℝ)))*H ≤
    (((Icc 1 H).filter (dlGood n l f)).card : ℝ)

def tags (n l : ℕ) (f : ℕ → Scope) (L : Scope) (H : ℕ) : Scope :=
  (Icc 1 H).filter (fun a => dlGood n l f a ∧ ∀ p ∈ L, ¬p ∣ a)

structure Tagged (n b l : ℕ) (f : ℕ → Scope) (L : Scope) : Prop where
  many : supplyTags l f n b
  avoid : ∀ p ∈ L, n < p
  cost : 4*b*L.card ≤ n

variable {l n b D H a : ℕ} {f : ℕ → Scope} {L S : Scope}

theorem mem_tags : a ∈ tags n l f L H ↔
    (1 ≤ a ∧ a ≤ H) ∧ dlGood n l f a ∧ ∀ p ∈ L, ¬p ∣ a := by
  simp [tags]

theorem tags_mono {h : ℕ} (e : h ≤ H) : tags n l f L h ⊆ tags n l f L H := by
  intro t ht
  obtain ⟨⟨lp,u⟩,s⟩ := mem_tags.mp ht
  exact mem_tags.mpr ⟨⟨lp,u.trans e⟩,s⟩

theorem good_loss (l n H : ℕ) (f : ℕ → Scope) (L : Scope) (np : 0 < n) (le : ∀ p ∈ L, n < p) :
    ((Icc 1 H).filter (dlGood n l f)).card ≤
    (tags n l f L H).card + L.card * (H/n) := by
  let T (p : ℕ) := (range H.succ).filter fun a => a ≠ 0 ∧ p ∣ a
  have sub : ((Icc 1 H).filter (dlGood n l f)) ⊆ tags n l f L H ∪ L.biUnion T := by
    intro a ha
    obtain ⟨r,h⟩ := mem_filter.mp ha
    obtain ⟨u,v⟩ := mem_Icc.mp r
    by_cases b : ∀ p ∈ L, ¬p ∣ a
    · exact mem_union_left _ (mem_tags.mpr ⟨⟨u,v⟩,h,b⟩)
    push Not at b
    obtain ⟨p,hp,e⟩ := b
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr
      ⟨mem_range.mpr (by omega),by omega,e⟩⟩)
  refine (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  apply card_biUnion_le.trans
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
    sum_le_sum (s:=L) (f:=fun p => (T p).card) (g:=fun _ => H/n) (fun p hp => by
      rw [show (T p).card = H/p from Nat.card_multiples' H p]
      exact Nat.div_le_div_left (le p hp).le np)

theorem enough_tags (g : Tagged n b l f L) (pos : 2 ≤ b) (np : 0 < n)
    (hh : n^50 ≤ H) (e : 2*b*a ≤ (2*b-1)*H) :
    a ≤ (tags n l f L H).card := by
  have r := g.many H hh
  have hb : (0:ℝ) < b := by positivity
  have z : (4*(b:ℝ)-1)*H ≤ 4*(b:ℝ)*(((Icc 1 H).filter (dlGood n l f)).card:ℝ) := by
    field_simp at r
    linarith
  have j : (4*b-1)*H ≤ 4*b*((Icc 1 H).filter (dlGood n l f)).card := by
    rw [← Nat.cast_le (α:=ℝ), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 4*b)]
    push_cast
    exact z
  have w : 4*b*(L.card*(H/n)) ≤ H := by
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right _ g.cost).trans (Nat.mul_div_le ..)
  have h := Nat.mul_le_mul_left (4*b) (good_loss l n H f L np g.avoid)
  rw [mul_add] at h
  rw [Nat.sub_mul,one_mul,mul_assoc,mul_assoc] at j
  rw [Nat.sub_mul,one_mul,mul_assoc,mul_assoc] at e
  apply le_of_mul_le_mul_left _ (by omega : 0 < 2*b)
  rw [mul_assoc,mul_assoc]
  rw [mul_assoc 4 b _,mul_assoc 4 b (tags n l f L H).card] at h
  have : H ≤ b * H := Nat.le_mul_of_pos_left _ (by omega)
  omega

end
end Erdos1189.Dense
