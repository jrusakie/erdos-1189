import Erdos1189.AdaptiveRow
namespace Erdos1189.Adaptive
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

/-! Add a function on one support. All smaller and incomparable
supports are unchanged. -/

variable {w : Index → R} {F : List (Raw R × R)}
    {φ : R →+* K}

def amend (w : Index → R) (S : Mask) (f : Index → R) (b : Index) :=
  w b + if b.support = S then f b else 0

def due (r : ℕ) (f : Index → R) (e : Index) := ((adjacent r e).map f).sum

theorem due_add (w f : Index → R) (r : ℕ) (e : Index) :
    amountDue r (amend w e.support f) e = amountDue r w e + due r f e := by
  rw [amountDue,amountDue,due,adjacent]
  generalize neighbors _ _ = a
  induction a with
  | nil => simp
  | cons b a ih =>
    by_cases q : b.support = e.support
    · simp [amend,q,ih]
      abel
    simp [amend,q,ih,add_assoc]

theorem untouched (q : ¬S ⊆ e.support) (w f : Index → R) (r : ℕ) :
    amountDue r (amend w S f) e = amountDue r w e := by
  unfold amountDue
  congr 1
  apply List.map_congr_left
  intro b h
  have v := Finsupp.support_mono (show b ≤ e from fun i => ((mem_neighbors.mp h) i).2.1)
  simp [amend,show b.support ≠ S from fun d => q (d ▸ v)]

variable [DecidableEq R]

theorem due_response (φ : R →+* K) (F : List (Raw R × R)) (r : ℕ) (e : Index) :
    φ (due r (weights F) e) = response φ F (line K r e) := by
  rw [due,line,localRow]
  generalize adjacent _ _ = a
  induction a with
  | nil => simp [parse]
  | cons b a ih =>
    simp [parse,ih,read_weights]

theorem correction (φ : R →+* K) (F : List (Raw R × R)) (r : ℕ) (w : Index → R) (e : Index) :
    φ (amountDue r (amend w e.support (weights F)) e) =
      φ (amountDue r w e) + response φ F (line K r e) := by
  rw [due_add,map_add,due_response]

def shortfall (r : ℕ) (w : Index → R) (e : Index) :=
  target R e - amountDue r w e

theorem settled (φ : R →+* K) :
    amountDue r (amend w e.support (weights F)) e = target R e ↔
    response φ F (line K r e) = φ (shortfall r w e) := by
  rw [←φ.injective.eq_iff,correction,shortfall,map_sub]
  exact ⟨fun h => by rw [←h,add_sub_cancel_left],fun h => by rw [h,add_sub_cancel]⟩

end Erdos1189.Adaptive
