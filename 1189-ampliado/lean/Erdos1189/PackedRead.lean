import Erdos1189.PackedRounds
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

/-! Deletions are queried on the compressed existential indicator.
Only sets of size at most k are read, so every deletion fits too. -/

def accept (F : Device → Device) (P : Readout → Readout) (u : List ℕ) :=
  P (finish (projected F u u))

def deletions (P : Readout → Readout) (M : Readout) : List ℕ → Readout
  | [] => fixed 1
  | i::w => P (times (refuse M i) (deletions P M w))

def run (F : Device → Device) (P : Readout → Readout) (u : List ℕ) :=
  let M := accept F P u
  P (times M (deletions P M u))

theorem contracted (d : u.Nodup) (v : legal u) (f : sound u k x F)
    (s : S ⊆ u.toFinset) (b : S.card ≤ k) (w : List ℕ) (ξ : ℂ) (a : ℕ → ℕ) :
    evaluate u ξ (projected F u w) S a =
    evaluate u ξ (forget (completeLine u) w) S a := by
  rw [evaluation d,evaluation d,view,view]
  apply sum_congr rfl
  intro e t
  rw [(correct d v f w S s b e t).1]

theorem accept_ok (d : u.Nodup) (v : legal u) (f : sound u k x F)
    (g : short u k P) (s : S ⊆ u.toFinset) (b : S.card ≤ k) :
    Register.score (accept F P u) u (bits S) = Register.score (permit u) u (bits S) := by
  rw [accept,valid d b g,permit]
  apply Rat.cast_injective (α:=ℂ)
  rw [finish_score d 1,finish_score d 1,←evaluation d,←evaluation d]
  exact contracted d v f s b u 1 _

theorem deletions_ok (d : u.Nodup) (v : legal u) (f : sound u k x F)
    (g : short u k P) (s : S ⊆ u.toFinset) (b : S.card ≤ k) (w : List ℕ) :
    Register.score (deletions P (accept F P u) w) u (bits S) =
      Register.score (every (permit u) w) u (bits S) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [deletions,valid d b g,every,times_score,times_score,ih,refuse,refuse,
      plus_score,plus_score,minus_score,minus_score,times_score,times_score,
      omit_score,omit_score,accept_ok d v f g ((erase_subset i S).trans s)
        ((card_le_card (erase_subset i S)).trans b)]

theorem agrees (d : u.Nodup) (v : legal u) (f : sound u k x F)
    (g : short u k P) (s : S ⊆ u.toFinset) (b : S.card ≤ k) :
    Register.score (run F P u) u (bits S) = Register.score (program u) u (bits S) := by
  simp only [run,program]
  rw [valid d b g,times_score,times_score,deletions_ok d v f g s b,accept_ok d v f g s b]

theorem reads (d : u.Nodup) (v : legal u) (f : sound u k x F)
    (g : short u k P) (s : S ⊆ u.toFinset) (b : S.card ≤ k) :
    Register.score (run F P u) u (bits S) = if IsIrreducibleCoveringSet S then 1 else 0 :=
  (agrees d v f g s b).trans (Orbit.reads d v s)

theorem final_width (g : short u k P) (F : Device → Device) :
    width (run F P u) ≤ Hankel.limit binarySet u k 2 := (g _).1

end
end Erdos1189.Packed
