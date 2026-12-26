import Erdos1189.MarkKernel
import Erdos1189.OnlyShort
import Erdos1189.Decision
/-! Read any degree-j spectrum and the actual minimizer from a single arithmetic matrix. -/
namespace Erdos1189.Row
open Finset Erdos1189.Span Erdos1189.Phase
variable {Z : Type} {L k m i j n r d : ℕ} {u v : List ℕ} {S T U D : Finset ℕ}
    {b c e : Index} {ξ : ℂ}

open Grid Transport Transport.Direct
variable {x a : ℕ}

def layer (k x j : ℕ) := (minimal (pool x) k).filter fun S => S.card = j

theorem layer_iff (t : j ≤ k) :
    S ∈ layer k x j ↔ IsIrreducibleCoveringSet S ∧ S.card = j ∧ height S ≤ x := by
  rw [layer,mem_filter,minimal_iff (pool_labels x)]
  constructor
  · rintro ⟨⟨q,_,h⟩,e⟩
    exact ⟨h,e,height_le fun _ s => (mem_Icc.mp (mem_filter.mp (q s)).1).2⟩
  · rintro ⟨h,e,w⟩
    exact ⟨⟨pool_mem h (fun _ m => (below_height m).trans w),e.le.trans t,h⟩,e⟩

theorem spectrum (t : j ≤ k) :
    a ∈ (layer k x j).image height ↔ a ∈ largestModulus j ∧ a ≤ x := by
  constructor
  · intro l
    obtain ⟨A,m,rfl⟩ := mem_image.mp l
    obtain ⟨h,q,s⟩ := (layer_iff t).mp m
    exact ⟨⟨A,h,q,at_height h.1.nonempty⟩,s⟩
  · rintro ⟨⟨A,h,q,y⟩,s⟩
    have e := (at_height h.1.nonempty).unique y
    exact mem_image.mpr ⟨A,(layer_iff t).mpr ⟨h,q,e.le.trans s⟩,e⟩

def first (k x : ℕ) :=
  let Z := firsts (layer k x k)
  if l : Z.Nonempty then some (readOne Z l) else none

theorem first_ok (h : first k x = some S) :
    IsIrreducibleCoveringSet S ∧ S.card = k ∧ IsLeast (largestModulus k) (height S) ∧ height S ≤ x := by
  unfold first at h
  dsimp only at h
  split at h
  next v =>
    obtain rfl := Option.some.inj h
    obtain ⟨q,y⟩ := mem_filter.mp (readOne_info v).1
    obtain ⟨a,b,c⟩ := (layer_iff le_rfl).mp q
    refine ⟨a,b,⟨⟨_,a,b,at_height a.1.nonempty⟩,fun i t => ?_⟩,c⟩
    rcases le_total i x with l|l
    · obtain ⟨A,m,rfl⟩ := mem_image.mp ((spectrum le_rfl).mpr ⟨t,l⟩)
      exact y A m
    exact c.trans l
  · contradiction

theorem first_eq (k x : ℕ) : (first k x).map height = orders k x k := by
  cases h : first k x with
  | none =>
    cases t : orders k x k with
    | none => rfl
    | some a =>
      obtain ⟨l,g⟩ := (orders_iff le_rfl).mp t
      obtain ⟨A,q,_⟩ := mem_image.mp ((spectrum le_rfl).mpr ⟨l.1,g⟩)
      have v := firsts_full (show (layer k x k).Nonempty from ⟨A,q⟩)
      rw [first,dite_eq_left v] at h
      contradiction
  | some A =>
    exact ((orders_iff le_rfl).mpr (first_ok h).2.2).symm
end Erdos1189.Row
