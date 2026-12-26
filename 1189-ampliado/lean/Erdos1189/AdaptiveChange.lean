import Erdos1189.AdaptiveFit
namespace Erdos1189.Adaptive
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

/-! Interface of a local solver. It either changes coefficients of that
support alone, or signals a cover (guaranteed at depth k+1). -/

abbrev Solver (R : Type) := Mask → Raw R → Option (Raw R)
abbrev Data (R : Type) := Collection × Raw R

def onlyOn (B C : Raw R) (S : Mask) :=
  ∀ b : Index, b.support ≠ S → weight C b = weight B b

def solves (U : Mask) (k r : ℕ) (f : Solver R) :=
  ∀ S ⊆ U, ∀ B,
    match f S B with
    | some C => onlyOn B C S ∧ cleared S k r C
    | none => r = k+1 → IsCoveringSet S

variable {B C' : Raw R} {f : Solver R} {s : Data R}

theorem same_due (h : onlyOn B C' S) (q : ¬S ⊆ e.support) (r : ℕ) :
    amountDue r (weight C') e = amountDue r (weight B) e := by
  unfold amountDue
  congr 1
  apply List.map_congr_left
  intro b g
  have v := Finsupp.support_mono (show b ≤ e from fun i => ((mem_neighbors.mp g) i).2.1)
  exact h b (fun d => q (d ▸ v))

variable [DecidableEq R]

def byRows (R : Type) [Field R] [DecidableEq R] (k r : ℕ) : Solver R :=
  fun S B => (patch S k r B).map (store B S)

theorem byRows_ok (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (φ : R →+* K) (k r : ℕ) : solves U k r (byRows R k r) := by
  intro S s B
  have h := patch_sound η v φ s k r B
  rw [byRows]
  cases z : patch S k r B with
  | none => rw [z] at h; exact h
  | some F =>
    rw [z] at h
    exact ⟨fun b t => by simp [unpack,amend,t],h⟩

def fails (U : Mask) (k r : ℕ) (s : Data R) (e : Index) :=
  Search.failure s.1 U k r (weight s.2) false e

def choose (U : Mask) (k r : ℕ) (s : Data R) :=
  Search.query s.1 U k r (active s.2) (weight s.2) false

def lowest (U : Mask) (k r : ℕ) (s : Data R) (S : Mask) :=
  (∃ e, fails U k r s e ∧ e.support = S) ∧
  ∀ c, fails U k r s c → S.card ≤ c.support.card

theorem chosen (g : choose U k r s = some e) : lowest U k r s e.support := by
  obtain ⟨a,t⟩ := Search.found (finite s.2) g
  exact ⟨⟨e,a,rfl⟩,t⟩

omit [DecidableEq R] in
theorem within (g : lowest U k r s S) : S ⊆ U ∧ S.card ≤ k ∧ unblocked s.1 S := by
  obtain ⟨_,m,rfl⟩ := g.1
  exact ⟨(entry_iff.mp m.1).1.1,(entry_iff.mp m.1).1.2,m.2.2.1⟩

end Erdos1189.Adaptive
