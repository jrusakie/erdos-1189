import Erdos1189.PriceTriangle
/-! The three choices (2,2), (1,3) and (2,3) split the integral subtotals. -/
namespace Erdos1189.Pattern
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {u v : List ℕ} {S T U D : Finset ℕ}
    {L k m i j n r d : ℕ} {b c : Index} {a g : ℕ → ℕ} {f p : Index → ℚ}

def integral (x y e f g : ℕ) (m n : ℕ) :=
  72 ∣ 24*m*x + 18*n*y + 6*e + 9*f + 8*g

theorem digits {x y e f g : ℕ} (a : x ≤ 1) (b : y ≤ 1) (c : e ≤ 5)
    (d : f ≤ 1) (h : g ≤ 2) (t : 0 < x+y+e+f+g) :
    (integral x y e f g 2 3 ↔ integral x y e f g 2 2 ∨ integral x y e f g 1 3) ∧
    (integral x y e f g 2 2 → x = 1 ∧ y = 0) ∧
    (integral x y e f g 1 3 → x = 0 ∧ y = 1) := by
  unfold integral
  by_cases q : 6 ∣ 9*f + 8*g
  · have u : f = 0 ∧ g = 0 := by omega
    rw [u.1,u.2]
    rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;>
      rcases (show y=0 ∨ y=1 by omega) with rfl|rfl <;> omega
  omega

theorem partitioned (s : T ⊆ Nine) (v : T ≠ ∅) :
    (T ∈ groups 72 k Nine (assign 2 3) ↔
      T ∈ groups 72 k Nine (assign 2 2) ∨ T ∈ groups 72 k Nine (assign 1 3)) ∧
    (T ∈ groups 72 k Nine (assign 2 2) → bit T 3 = 1 ∧ bit T 4 = 0) ∧
    (T ∈ groups 72 k Nine (assign 1 3) → bit T 3 = 0 ∧ bit T 4 = 1) := by
  have g : bit T 9 + bit T 18 ≤ 2 := Nat.add_le_add (bit_le _ _) (bit_le _ _)
  obtain ⟨e,l,r⟩ := digits (bit_le _ _) (bit_le _ _) (common_le _) (bit_le _ _) g (digits_pos s v)
  simp only [mem_groups,s,true_and,full_sum s]
  unfold integral at e l r
  exact ⟨by rw [e]; tauto,fun p => l p.2.2,fun p => r p.2.2⟩

theorem no_price (k : ℕ) : ¬ Priced 72 k Nine := by
  apply triangle (a:=assign 2 2) (g:=assign 1 3) (z:=assign 2 3)
    (fun i _ => assign_pos (by decide) (by decide) i)
    (fun i _ => assign_pos (by decide) (by decide) i)
    (fun i _ => assign_pos (by decide) (by decide) i)
  · ext T
    rw [mem_union]
    by_cases q : T ⊆ Nine ∧ T ≠ ∅
    · exact (partitioned q.1 q.2).1
    simp only [mem_groups]; tauto
  · apply disjoint_left.mpr
    intro T m h
    obtain ⟨l,s,_⟩ := mem_groups.mp m
    have e := (partitioned (k:=k) s l).2
    exact one_ne_zero ((e.1 m).1.symm.trans (e.2 h).1)
  · intro T m i v
    obtain ⟨l,s,_⟩ := mem_groups.mp m
    have t := (bit_zero _ _).mp ((partitioned s l).2.1 m).2
    have y : i ≠ 4 := fun e => t (e ▸ v)
    simp [assign,y]
  · intro T m i v
    obtain ⟨l,s,_⟩ := mem_groups.mp m
    have t := (bit_zero _ _).mp ((partitioned s l).2.2 m).1
    have y : i ≠ 3 := fun e => t (e ▸ v)
    simp [assign,y]

theorem nine_not : ¬ IsCoveringSet Nine := by
  intro h
  have v := (prices (k:=Nine.card) nine_valid).mpr ⟨Nine,Subset.rfl,le_rfl,h⟩
  rw [nine_period] at v
  exact no_price _ v
end
end Erdos1189.Pattern
