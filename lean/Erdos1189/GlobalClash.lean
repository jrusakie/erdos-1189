import Erdos1189.GlobalInvariant
namespace Erdos1189.Global
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep Erdos1189.Adaptive Erdos1189.Cross
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
variable {A₀ B F V W : Raw R} {φ : R →+* K} {z : R}
variable [DecidableEq R] {G : Frame R} {J : Finset Index}

/-! An unsuccessful pivot produces an explicit incompatible combination,
whose origin coefficient is the error at the newly requested row. -/

omit [DecidableEq R] in
theorem switch (f : Index → R) (e : Index) (z : R) (B : Raw R) :
    dot (fun i => f i + (if e = i then 1 else 0)*z) B =
      dot f B + weight B e * z := by
  rw [←weight_dot]
  induction B with
  | nil => simp [dot]
  | cons t B ih =>
    rw [show dot _ (t::B) = _ + dot (fun i => f i + (if e = i then 1 else 0)*z) B from rfl,ih]
    simp only [dot,List.map_cons,List.sum_cons]
    ring

theorem inconsistent (g : maintains U k r P A₀ B G H J)
    (q : openRow U k r P e) (l : amountDue r (weight B) e ≠ target R e)
    (a : ∀ b, boxColumn U r b → byRow r b (rowAt r e G) = 0) :
    obstruction U k r P (rowAt r e G) := by
  have v := allowed g q
  refine ⟨v,?_,a⟩
  let z := target R e - amountDue r (weight B) e
  have d : dot (target R) (rowAt r e G) =
      dot (fun i => amountDue r (weight B) i + (if e = i then 1 else 0)*z) (rowAt r e G) := by
    apply dot_same (row_keys g.1 r e)
    intro i p
    by_cases t : e = i
    · subst i; simp [z]
    have m := (mem_insert.mp p).resolve_left (Ne.symm t)
    rw [ite_eq_right t,zero_mul,add_zero,←Cross.charge,(g.2.2.2.2.1 i m).1]
  rw [←target_dot,d,switch,zero_value v a,lead g.1 (new_row g l),one_mul,zero_add]
  exact sub_ne_zero.mpr l.symm

theorem limit (g : maintains U k r P A₀ B G H J) :
    G.length ≤ (ledger U k r).card ∧ G.length ≤ (r+1)^U.card := by
  have w : H ⊆ ledger U k r := fun _ m => (g.2.1 _ m).1
  have d : J ⊆ Tape.opts (fun _ => range (r+1)) (U.sort (· ≤ ·)) := by
    intro b m
    rw [Tape.opts_iff (sort_nodup _ _),sort_toFinset]
    have t := g.2.2.1 b m
    exact ⟨t.1,fun i _ => mem_range.mpr (Nat.lt_succ_of_le (t.2 _))⟩
  have t (u : List ℕ) :
      (Tape.opts (fun _ => range (r+1)) u).card ≤ (r+1)^u.length := by
    induction u with
    | nil => simp [Tape.opts]
    | cons i u ih =>
      rw [Tape.opts,List.length_cons,pow_succ']
      apply card_image_le.trans
      rw [card_product,card_range]
      exact Nat.mul_le_mul_left _ ih
  obtain ⟨_,_,_,_,_,_,h,j⟩ := g
  exact ⟨h.ge.trans (card_le_card w),
    j.ge.trans ((card_le_card d).trans (by simpa using t (U.sort (· ≤ ·))))⟩

end Erdos1189.Global
