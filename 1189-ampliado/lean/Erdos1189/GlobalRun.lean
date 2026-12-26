import Erdos1189.GlobalClash
namespace Erdos1189.Global
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep Erdos1189.Adaptive Erdos1189.Cross
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
variable {A₀ B F V W : Raw R} {φ : R →+* K} {z : R}
variable [DecidableEq R] {G : Frame R} {J : Finset Index}

/-! Fully implicit separation on both sides. A certificate of exclusion
or a conflicting linear combination is returned at every depth. -/

abbrev Result (R : Type) := Except (Raw R) (Raw R)

def fit (U : Mask) (k r : ℕ) (P : Collection) : ℕ → Raw R → Frame R → Result R
  | 0,_,_ => .error []
  | n+1,B,G =>
    match Search.query P U k r (Adaptive.active B) (weight B) false with
    | none => .ok B
    | some e =>
      match select U r (rowAt r e G) with
      | none => .error (rowAt r e G)
      | some b => fit U k r P n (change r G e b B) (Cross.advance r G e b)

def test (R : Type) [Field R] [DecidableEq R] (U : Mask) (k r : ℕ) (P : Collection) :=
  fit U k r P ((r+1)^U.card+1) ([] : Raw R) []

def good (U : Mask) (k r : ℕ) (P : Collection) : Result R → Prop
  | .error A => obstruction U k r P A
  | .ok B => confirms k r U P (weight B)

theorem fit_ok (g : maintains U k r P A₀ B G H J) (t : (r+1)^U.card < n + G.length) :
    good U k r P (fit U k r P n B G) := by
  induction n generalizing B G H J with
  | zero =>
    rw [zero_add] at t
    exact False.elim (not_lt_of_ge (limit g).2 t)
  | succ n ih =>
    rw [fit]
    cases z : Search.query P U k r (Adaptive.active B) (weight B) false with
    | none => exact Search.confirms_all (Adaptive.finite _) z
    | some e =>
      obtain ⟨a,_,m,w⟩ := (Search.found (Adaptive.finite _) z).1
      have l : openRow U k r P e := ⟨a,m⟩
      have h := column (allowed g l)
      dsimp only
      cases p : select U r (rowAt r e G) with
      | none => rw [p] at h; exact inconsistent g l w h
      | some b =>
        rw [p] at h
        apply ih (improved g l h.1 h.2)
        rw [Cross.advance,List.length_cons]
        omega

theorem test_ok (R : Type) [Field R] [DecidableEq R] (U : Mask) (k r : ℕ) (P : Collection) :
    good U k r P (test R U k r P) :=
  fit_ok (starts U k r P []) (Nat.lt_succ_self _)

def clash (R : Type) [Field R] [DecidableEq R] (U : Mask) (k r : ℕ) (P : Collection) :=
  match test R U k r P with
  | .error _ => true
  | .ok _ => false

theorem alternative (R : Type) [Field R] [DecidableEq R] (U : Mask) (k r : ℕ) (P : Collection) :
    clash R U k r P = true ↔ ¬ ∃ w : Index → R, confirms k r U P w := by
  have t := test_ok R U k r P
  rw [clash]
  cases p : test R U k r P with
  | ok B =>
    rw [p] at t
    exact iff_of_false Bool.false_ne_true (fun n => n ⟨weight B,t⟩)
  | error A =>
    rw [p] at t
    exact iff_of_true rfl (fun ⟨_,h⟩ => incompatible t h)

end Erdos1189.Global
