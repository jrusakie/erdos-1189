import Erdos1189.PackedBase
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

/-! Masking, taking complements and cyclic convolution preserve
both the coefficients and the inactive-site condition. -/

theorem gated (d : u.Nodup) (h : tracks u k X Y) (i : ℕ) (G : Device) :
    tracks u k (collect i G X) (collect i G Y) := by
  intro S s b e t
  obtain ⟨g,l⟩ := h S s b e t
  rw [collect_at d,collect_at d,g]
  exact ⟨rfl,fun y => l (right_ne_zero_of_mul (right_ne_zero_of_mul y))⟩

theorem scalar (d : u.Nodup) (h : tracks u k X Y) (r : ℚ) :
    tracks u k (mult r X) (mult r Y) := by
  intro S s b e t
  obtain ⟨g,l⟩ := h S s b e t
  rw [mult_at d,mult_at d,g]
  exact ⟨rfl,fun y => l (right_ne_zero_of_mul y)⟩

theorem flip (d : u.Nodup) (h : tracks u k X Y) :
    tracks u k (complement X) (complement Y) := by
  intro S s b e t
  obtain ⟨g,l⟩ := h S s b e t
  have f := ((opts_iff d).mp t).1
  rw [complement_at f,complement_at f,g]
  refine ⟨rfl,fun y i m z => ?_⟩
  by_cases q : e = 0
  · simp [q]
  by_cases w : value Y u S e = 0
  · exact (y (by simp [q,w])).elim
  exact l w _ m z

theorem both (d : u.Nodup) (v : legal u) (h : tracks u k X Y) (q : tracks u k V R) :
    tracks u k (star X V) (star Y R) := by
  intro S s b e t
  rw [convolution d,convolution d]
  constructor
  · apply sum_congr rfl
    intro a m
    rw [(h S s b _ m).1,(q S s b _ (sub_mem d v e a)).1]
  intro y i m z
  obtain ⟨a,n,p⟩ := exists_ne_zero_of_sum_ne_zero y
  have l := (h S s b _ n).2 (left_ne_zero_of_mul p) i m z
  have g := (q S s b _ (sub_mem d v e a)).2 (right_ne_zero_of_mul p) i m z
  have f := congrArg (fun c : Index => c i) (minus_plus d v n t)
  change add u (sub u e a) a i = e i at f
  rw [add_at m,g,l] at f
  simpa [plusAt] using f.symm

end
end Erdos1189.Packed
