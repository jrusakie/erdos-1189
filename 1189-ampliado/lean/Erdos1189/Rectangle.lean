import Erdos1189.Plans
import Erdos1189.Ensamblar
import Mathlib.Data.Fintype.Option
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace Erdos1189.Box
open Finset
open scoped Classical
noncomputable section

def rect (p q e : ℕ) : Plan Bool (Option Bool) where
  size := fun v => if v then p else q
  scope := fun r => match r with
    | none => {true,false}
    | some v => {v}
  quota := fun r => match r with
    | none => 2 * e
    | some true => p - 2
    | some false => q - e

def avail {V : Type} (p : ℕ) (i : V) (M : Finset (Vector V)) :=
  range p \ M.image (fun a => a i)

theorem avail_le {V : Type} (p : ℕ) (i : V) (M : Finset (Vector V)) :
    p ≤ (avail p i M).card + M.card := by
  have h := le_card_sdiff (M.image (fun a => a i)) (range p)
  rw [card_range] at h
  have k : (M.image (fun a => a i)).card ≤ M.card := card_image_le
  unfold avail
  omega

theorem rect_critical {p q e : ℕ} (p2 : 2 ≤ p) (e0 : 0 < e) (eq : e ≤ q) :
    Critical (rect p q e) := by
  constructor
  · let M : Marks Bool (Option Bool) := fun r => match r with
      | none => duo true false (range 2 ×ˢ range e)
      | some true => mono true (Ico 2 p)
      | some false => mono false (Ico e q)
    refine ⟨M,?_,?_⟩
    · rintro (_|(_|_))
      · exact (duo_le _ _ _).trans (by simp [rect])
      · exact (mono_le _ _).trans (by simp [rect])
      · exact (mono_le _ _).trans (by simp [rect])
    intro x hx
    by_cases h : 2 ≤ x true
    · exact ⟨some true,mono_hit (mem_Ico.mpr ⟨h,hx true⟩)⟩
    by_cases g : e ≤ x false
    · exact ⟨some false,mono_hit (mem_Ico.mpr ⟨g,hx false⟩)⟩
    exact ⟨none,duo_hit (by decide : false ≠ true)
      (mem_product.mpr ⟨mem_range.mpr (lt_of_not_ge h),mem_range.mpr (lt_of_not_ge g)⟩)⟩
  intro M w c
  let X := avail p true (M (some true))
  let Y := avail q false (M (some false))
  let B := (M none).image fun a => (a true,a false)
  have wp : (M (some true)).card ≤ p - 2 := w _
  have wq : (M (some false)).card ≤ q - e := w _
  have wn : (M none).card ≤ 2*e := w _
  have hp : p ≤ X.card + (M (some true)).card := avail_le _ _ _
  have hq : q ≤ Y.card + (M (some false)).card := avail_le _ _ _
  have hb : B.card ≤ (M none).card := card_image_le
  have notslack : ¬ (2 < X.card ∨ e < Y.card ∨ B.card < 2*e) := by
    intro ex
    obtain ⟨u,hu,v,hv,hh⟩ := Ensamblar.pair X Y B 2 e (by decide) e0
      (by omega) (by omega) (hb.trans wn) ex
    let x : Bool → ℕ := fun i => if i then u else v
    have valid : Valid (rect p q e).size x := by
      rintro (_|_)
      · exact mem_range.mp (mem_sdiff.mp hv).1
      · exact mem_range.mp (mem_sdiff.mp hu).1
    obtain ⟨r,h⟩ := c x valid
    rcases r with (_|(_|_))
    · exact hh ((two (i:=true) (j:=false) (x:=x) (U:=M none)).mp h)
    · exact (mem_sdiff.mp hv).2 (one.mp h)
    · exact (mem_sdiff.mp hu).2 (one.mp h)
  rintro (_|(_|_)) <;> simp only [rect] <;> omega

theorem rect_total {p q e : ℕ} (p2 : 2 ≤ p) (eq : e ≤ q) :
    total (rect p q e) + 2 = p + q + e := by
  simp [total, Fintype.sum_option, rect]
  omega

end
end Erdos1189.Box
