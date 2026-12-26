import Erdos1189.ProfileQuery
namespace Erdos1189.Profile
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open Transport Transport.Direct
variable {y : ℕ} {w : Index → FieldAt k} {F : Collection}
variable {f : ℕ → Mask} {Q : Mask → Prop} [DecidablePred Q] {B : Raw R} {M : List Index}
    {G : Mask} {y₀ : Index}

/-! The global solver, with a matching-profile search in place of
the literal blocked-set search. -/

open Erdos1189.Cross Erdos1189.Global Erdos1189.Adaptive
variable [DecidableEq R] {G₀ : Frame R} {A₀ : Raw R} {J : Finset Index}

def fit (U : Mask) (k r : ℕ) (Q : Mask → Prop) [DecidablePred Q] (f : ℕ → Mask) : ℕ → Raw R → Frame R → Result R
  | 0,_,_ => .error []
  | n+1,B,G₀ =>
    match query U k r Q f B with
    | none => .ok B
    | some e =>
      match select U r (rowAt r e G₀) with
      | none => .error (rowAt r e G₀)
      | some b => fit U k r Q f n (change r G₀ e b B) (Cross.advance r G₀ e b)

def test (R : Type) [Field R] [DecidableEq R] (U : Mask) (k r : ℕ) (Q : Mask → Prop) [DecidablePred Q] (f : ℕ → Mask) :=
  fit U k r Q f ((r+1)^U.card+1) ([] : Raw R) []

theorem fit_ok (d : respects f Q) (t₀ : represents Q U P) (g : maintains U k r P A₀ B G₀ H J) (t : (r+1)^U.card < n + G₀.length) :
    good U k r P (fit U k r Q f n B G₀) := by
  induction n generalizing B G₀ H J with
  | zero =>
    rw [zero_add] at t
    exact False.elim (not_lt_of_ge (Global.limit g).2 t)
  | succ n ih =>
    rw [fit]
    have y := correct (k:=k) (r:=r) (B:=B) d t₀
    cases z : query U k r Q f B with
    | none => rw [z] at y; exact y
    | some e =>
      rw [z] at y
      obtain ⟨l,w⟩ := y
      have h := column (allowed g l)
      dsimp only
      cases p : select U r (rowAt r e G₀) with
      | none => rw [p] at h; exact inconsistent g l w h
      | some b =>
        rw [p] at h
        apply ih (Global.improved g l h.1 h.2)
        rw [Cross.advance,List.length_cons]
        omega

theorem test_ok (R : Type) [Field R] [DecidableEq R] (U : Mask) (k r : ℕ) (d : respects f Q) (t₀ : represents Q U P) :
    good U k r P (test R U k r Q f) :=
  fit_ok d t₀ (Global.starts U k r P []) (Nat.lt_succ_self _)


def live (k r : ℕ) (Q : Mask → Prop) [DecidablePred Q] (f : ℕ → Mask) (U : Mask) :=
  match test (FieldAt k) U k r Q f with
  | .error _ => true
  | .ok _ => false

theorem decision (d : respects f Q) (a : represents Q U P) :
    live k r Q f U = true ↔ conflict k r P U := by
  have t := test_ok (FieldAt k) U k r d a
  rw [live,conflict,alternative]
  cases v : test (FieldAt k) U k r Q f with
  | ok B =>
    rw [v] at t
    exact iff_of_false Bool.false_ne_true (fun n => n ⟨weight B,t⟩)
  | error A =>
    rw [v] at t
    exact iff_of_true rfl (fun ⟨_,h⟩ => incompatible t h)

end Erdos1189.Profile
