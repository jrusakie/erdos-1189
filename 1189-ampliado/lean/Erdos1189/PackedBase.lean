import Erdos1189.PackedContract
namespace Erdos1189.Packed
open Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}
variable {F : Device → Device} {P : Readout → Readout} {M N : Readout}

/-! Each coefficient with a nonzero exponent at an unused site
must vanish. This is the invariant that permits grade truncation. -/

def tracks (u : List ℕ) (k : ℕ) (X Y : Device) :=
  ∀ S ⊆ u.toFinset, S.card ≤ k → ∀ e ∈ opts digit u,
    value X u S e = value Y u S e ∧
    (value Y u S e ≠ 0 → ∀ i ∈ u, i ∉ S → e i = 0)

theorem shrink (d : u.Nodup) (f : sound u k x F) (e : tracks u k X Y) :
    tracks u k (F X) Y := by
  intro S s b a t
  obtain ⟨g,l⟩ := e S s b a t
  refine ⟨?_,l⟩
  rw [value,Hankel.preserves d f X (legal_letter d S t),←value,g]
  split
  · rfl
  next h => exact (Classical.byContradiction fun q => h (small_charge b (l q))).symm

theorem initial (d : u.Nodup) (k : ℕ) : tracks u k seed seed := by
  intro S _ _ e _
  refine ⟨rfl,fun h i m y => ?_⟩
  by_contra q
  apply h
  rw [value,seed,mono_score d]
  refine mul_eq_zero_of_right _ (prod_eq_zero (List.mem_toFinset.mpr m) ?_)
  simp [Indicator.letter,bits,y,q]

theorem origin (d : u.Nodup) (k : ℕ) : tracks u k pin pin := by
  intro S _ _ e t
  refine ⟨rfl,fun h i _ _ => ?_⟩
  rw [pin_score ((opts_iff d).mp t).1] at h
  by_cases z : e = 0
  · simp [z]
  exact (h (ite_eq_right z)).elim

end
end Erdos1189.Packed
