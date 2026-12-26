import Erdos1189.CrossInvariant
namespace Erdos1189.Cross
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep Erdos1189.Adaptive
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
variable {A₀ B F V W : Raw R} {φ : R →+* K} {z : R}
variable [DecidableEq R] {G : Frame R} {J : Finset Index}

/-! No list of all rows, columns, or neighbours enters this recursion.
Each successful pivot consumes one of at most r^|S| distinct columns. -/

def fit (S : Mask) (k r : ℕ) : ℕ → Raw R → Frame R → Option (Raw R)
  | 0,_,_ => none
  | n+1,B,G =>
    match Adaptive.test S k r B with
    | none => some B
    | some e =>
      match locateColumn S r (rowAt r e G) with
      | none => none
      | some b => fit S k r n (change r G e b B) (advance r G e b)

def dual (R : Type) [Field R] [DecidableEq R] (k r : ℕ) : Solver R :=
  fun S B => fit S k r (r^S.card+1) B []

theorem space_bound (u : List ℕ) (r : ℕ) :
    (Search.spells (letters r) u).card ≤ r^u.length := by
  induction u with
  | nil => simp [Search.spells,Tape.opts]
  | cons i u ih =>
    rw [Search.spells,Tape.opts,List.length_cons,pow_succ']
    apply card_image_le.trans
    have d : (letters r i).toFinset = (range (r+1)).erase 0 := by
      ext x
      simp [letters,and_comm]
    rw [card_product,d,card_erase_of_mem (by simp),card_range,Nat.add_sub_cancel]
    exact Nat.mul_le_mul_left _ ih

theorem limit (g : tracks S k r A₀ B G H J) :
    G.length ≤ r^S.card ∧ G.length ≤ (ledger S k r).card := by
  have t : J ⊆ Search.spells (letters r) (S.sort (· ≤ ·)) :=
    fun _ m => domain.mpr (g.2.2.1 _ m)
  have w : H ⊆ ledger S k r := fun _ m => (g.2.1 _ m).1
  obtain ⟨_,_,_,_,_,_,h,j⟩ := g
  exact ⟨j.ge.trans ((card_le_card t).trans (by simpa using space_bound (S.sort (· ≤ ·)) r)),
    h.ge.trans (card_le_card w)⟩

theorem run_ok (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (φ : R →+* K) (s : S ⊆ U) (g : tracks S k r A₀ B G H J)
    (t : r^S.card < n + G.length) :
    match fit S k r n B G with
    | some C => onlyOn A₀ C S ∧ cleared S k r C
    | none => r = k+1 → IsCoveringSet S := by
  induction n generalizing B G H J with
  | zero =>
    rw [zero_add] at t
    exact False.elim (not_lt_of_ge (limit g).1 t)
  | succ n ih =>
    rw [fit]
    cases z : Adaptive.test S k r B with
    | none => exact ⟨untouched g,reset z⟩
    | some e =>
      obtain ⟨a,u,w⟩ := issued z
      have l : atSupport S k r e := ⟨a,u⟩
      have x := allowed g l
      have h := detects x
      dsimp only
      cases p : locateColumn S r (rowAt r e G) with
      | none =>
        rw [p] at h
        have m : weight (rowAt r e G) e ≠ 0 := by rw [lead g.1 (new_row g w)]; exact one_ne_zero
        rintro rfl
        exact wins η v φ s x m h
      | some b =>
        rw [p] at h
        apply ih (improved g l h.1 h.2)
        rw [advance,List.length_cons]
        omega

theorem solves_dual (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (φ : R →+* K) (k r : ℕ) : solves U k r (dual R k r) := by
  intro S s B
  exact run_ok η v φ s (starts S k r B) (Nat.lt_succ_self _)

end Erdos1189.Cross
