import Erdos1189.AdaptiveStore
namespace Erdos1189.Adaptive
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

/-! Add independent rows within one support, testing after every change.
The fuel is an upper bound, never a set of indices to be traversed. -/

variable [DecidableEq R] {B : Raw R} {F : List (Raw R × R)}
    {φ : R →+* K}

def fit (S : Mask) (k r : ℕ) (B : Raw R) :
    ℕ → List (Raw R × R) → Option (List (Raw R × R))
  | 0,_ => none
  | n+1,F =>
    match test S k r (store B S F) with
    | none => some F
    | some e => if locate (reduce r F e) = none then none
                else fit S k r B n (pivot r (weight B) F e)

def patch (S : Mask) (k r : ℕ) (B : Raw R) :=
  fit S k r B ((r+2)^S.card+1) []

omit [DecidableEq R] in
theorem words (u : List ℕ) (r : ℕ) :
    (Tape.opts (Tape.power r) u).card ≤ (r+2)^u.length := by
  induction u with
  | nil => simp [Tape.opts]
  | cons i u ih =>
    rw [Tape.opts,List.length_cons,pow_succ']
    apply card_image_le.trans
    rw [card_product,Tape.power,card_range]
    exact Nat.mul_le_mul_left _ ih

omit [DecidableEq R] in
theorem capacity (U : Mask) (k r : ℕ) : (ledger U k r).card ≤ (r+2)^U.card := by
  have g : ledger U k r ⊆ Tape.opts (Tape.power r) (U.sort (· ≤ ·)) := by
    intro e t
    obtain ⟨q,h,_⟩ := entry_iff.mp t
    rw [Tape.power_iff (sort_nodup _ _),sort_toFinset]
    exact ⟨q.1,fun i m => h i (by simpa using m)⟩
  apply (card_le_card g).trans
  simpa using words (U.sort (· ≤ ·)) r

theorem local_sound (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (s : S ⊆ U) (j : trained φ r (weight B) H F) (a : H ⊆ ledger S k r)
    (t : (ledger S k r).card < n + H.card) :
    match fit S k r B n F with
    | some D => cleared S k r (store B S D)
    | none => r = k+1 → IsCoveringSet S := by
  induction n generalizing H F with
  | zero =>
    rw [zero_add] at t
    exact False.elim (not_lt_of_ge (card_le_card a) t)
  | succ n ih =>
    rw [fit]
    cases z : test S k r (store B S F) with
    | none => exact reset z
    | some e =>
      obtain ⟨g,y,w⟩ := issued z
      rw [unpack,←y] at w
      have u := new_failure j w
      dsimp only
      by_cases l : locate (reduce r F e) = none
      · rw [ite_eq_left l]
        rintro rfl
        rw [←y]
        exact win η v j (fun _ m => ((old_iff s v).mp (a m)).1) ((old_iff s v).mp g).1 u l
      · rw [ite_eq_right l]
        apply ih (train j l u) (insert_subset g a)
        rw [card_insert_of_notMem u]
        omega

theorem patch_sound (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (φ : R →+* K) (s : S ⊆ U) (k r : ℕ) (B : Raw R) :
    match patch S k r B with
    | some D => cleared S k r (store B S D)
    | none => r = k+1 → IsCoveringSet S := by
  apply local_sound η v s (initial φ _ _) (empty_subset _)
  simpa using Nat.lt_succ_of_le (capacity S k r)

end Erdos1189.Adaptive
