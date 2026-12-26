import Erdos1189.PackedOps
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

/-! Each potentially wide cyclic product goes through the verified
compression rounds before it is used again. -/

def block (F : Device → Device) (X : Device) : ℕ → Device
  | 0 => pin
  | h+1 => F (star (block F X h) (complement (mult ((h+1 : ℕ) : ℚ)⁻¹ X)))

def transform (F : Device → Device) (i : ℕ) (G X : Device) :=
  F (complement (block F (collect i G X) i))

def rounds (F : Device → Device) (G : ℕ → Device) (X : Device) : List ℕ → Device
  | [] => X
  | i::w => transform F i (G i) (rounds F G X w)

def cover (F : Device → Device) (u : List ℕ) :=
  F (complement (rounds F (congruent (period u.toFinset)) (F seed) u))

def projected (F : Device → Device) (u w : List ℕ) :=
  rounds F free (cover F u) w

theorem block_ok (d : u.Nodup) (v : legal u) (f : sound u k x F)
    (h : tracks u k X Y) (n : ℕ) : tracks u k (block F X n) (exclude Y n) := by
  induction n with
  | zero => exact origin d k
  | succ n ih => exact shrink d f (both d v ih (flip d (scalar d h _)))

theorem transform_ok (d : u.Nodup) (v : legal u) (f : sound u k x F)
    (h : tracks u k X Y) (i : ℕ) (G : Device) :
    tracks u k (transform F i G X) (anyOf i G Y) := by
  unfold transform Orbit.anyOf
  exact shrink d f (flip d (block_ok d v f (gated d h i G) i))

theorem cover_ok (d : u.Nodup) (v : legal u) (f : sound u k x F) :
    tracks u k (cover F u) (completeLine u) := by
  have y (w : List ℕ) :
      tracks u k (rounds F (congruent (period u.toFinset)) (F seed) w)
        (spread (period u.toFinset) seed w) := by
    induction w with
    | nil => exact shrink d f (initial d k)
    | cons i w ih => exact transform_ok d v f ih i _
  exact shrink d f (flip d (y u))

theorem correct (d : u.Nodup) (v : legal u) (f : sound u k x F) (w : List ℕ) :
    tracks u k (projected F u w) (forget (completeLine u) w) := by
  induction w with
  | nil => exact cover_ok d v f
  | cons i w ih => exact transform_ok d v f ih i _

end
end Erdos1189.Packed
