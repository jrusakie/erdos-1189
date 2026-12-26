import Erdos1189.ProfileAnswer
namespace Erdos1189.Profile
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open Transport Transport.Direct
variable {y : ℕ} {w : Index → FieldAt k} {F : Collection}
variable {f : ℕ → Mask} {Q : Mask → Prop} [DecidablePred Q] {B : Raw R} {M : List Index}
    {G : Mask} {y₀ : Index}

/-! Stand-alone negative certificate. Validate one sparse vector by a
single pass, including at a depth not known to work in general. -/

variable {V : Raw (FieldAt k)}

def clears (k r : ℕ) (Q : Mask → Prop) [DecidablePred Q] (f : ℕ → Mask)
    (U : Mask) (V : Raw (FieldAt k)) : Bool :=
  (query U k r Q f V).isNone

theorem clear_iff (d : respects f Q) (t : represents Q U P) :
    clears k r Q f U V = true ↔ confirms k r U P (Adaptive.weight V) := by
  have a := correct (B:=V) (k:=k) (r:=r) d t
  unfold clears
  cases v : query U k r Q f V with
  | none => rw [v] at a; exact iff_of_true rfl a
  | some e =>
    rw [v] at a
    exact iff_of_false Bool.false_ne_true fun h => a.2 (h e a.1.1 a.1.2)

theorem rejects (d : respects f Q) (h : Down Q) (s : U ⊆ Sweep.stock k x)
    (z : clears k r Q f U V = true) :
    ¬ ∃ S ⊆ U, S.card ≤ k ∧ Q S ∧ IsCoveringSet S := by
  obtain ⟨P,t⟩ := representable h U
  rintro ⟨S,u,c,v,b⟩
  have a := Global.forces s u (P:=P) ⟨c,(t _ u).mp v,b⟩ r
  rw [Global.conflict,Global.alternative] at a
  exact a ⟨_,(clear_iff d t).mp z⟩

theorem produces (d : respects f Q) (h : Down Q) (s : U ⊆ Sweep.stock k x)
    (a : Global.adequate k x r) (z : ¬ ∃ S ⊆ U, S.card ≤ k ∧ Q S ∧ IsCoveringSet S) :
    ∃ V, clears k r Q f U V = true := by
  obtain ⟨P,t⟩ := representable h U
  have b := test_ok (FieldAt k) U k r d t
  have q := mt (oracle d h a s).mp z
  rw [live] at q
  cases v : test (FieldAt k) U k r Q f with
  | error A => rw [v] at q; exact False.elim (q rfl)
  | ok B =>
    rw [v] at b
    exact ⟨B,(clear_iff d t).mpr b⟩

def properSize (k : ℕ) (S : Mask) := S.card < k

instance (k : ℕ) (S : Mask) : Decidable (properSize k S) := by
  unfold properSize; infer_instance

theorem size_down (k : ℕ) : Down (properSize k) :=
  fun _ _ h t => lt_of_le_of_lt (card_le_card h) t

theorem monochrome (k : ℕ) : respects (fun _ => ∅) (properSize k) := by
  intro A S h
  have e := congrArg Multiset.card h
  simp only [types,Multiset.card_map,card_val] at e
  rw [properSize,properSize,e]

end Erdos1189.Profile
