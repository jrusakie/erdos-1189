import Erdos1189.TrimBoth
/-! Finding a permitted covering set with only row restrictions. -/
namespace Erdos1189.Row
open Finset Erdos1189.Span Erdos1189.Phase
variable {Z : Type} {L k m i j n r d : ℕ} {u v : List ℕ} {S T U D : Finset ℕ}
    {b c e : Index} {ξ : ℂ}

open Grid Transport Transport.Direct
variable {A B C G W : Mask} {P F : Collection} {x : ℕ}
    {Q : Mask → Prop} [DecidablePred Q] {R : Mask → Prop} {rel : ℕ → ℕ → Prop}


def possible (Q : Mask → Prop) [DecidablePred Q] (M : List Col) (D : Mask) : Prop :=
  screen (fun S => S ⊆ D ∧ Q S) M = true

instance (Q : Mask → Prop) [DecidablePred Q] (M) : DecidablePred (possible Q M) :=
  fun _ => inferInstanceAs (Decidable (_ = true))

theorem possible_iff (v : ∀ i ∈ U, 1 < i) (d : Down Q) (D : Mask) :
    possible Q (table U k (k+1)) D ↔ ∃ A ⊆ D, Demand k U A ∧ Q A := by
  have y : Down (fun S => S ⊆ D ∧ Q S) :=
    fun S T s a => ⟨s.trans a.1,d _ _ s a.2⟩
  rw [possible,screen_iff v y]
  constructor
  · rintro ⟨S,h,t,⟨g,b⟩,w⟩
    exact ⟨S,g,⟨h,t,w⟩,b⟩
  rintro ⟨S,g,⟨h,t,w⟩,b⟩
  exact ⟨S,h,t,⟨g,b⟩,w⟩

theorem choose_ok (v : ∀ i ∈ U, 1 < i) (d : Down Q)
    (h : screen Q (table U k (k+1)) = true)
    (l : List ℕ) (all : ∀ i ∈ U, i ∈ l) (ord : l.Pairwise rel) :
    let A := Scalar.trim (possible Q (table U k (k+1))) l U
    (Demand k U A ∧ Q A) ∧ IsIrreducibleCoveringSet A ∧
      Dominant rel (fun B => Demand k U B ∧ Q B) A := by
  obtain ⟨B,m,t,a,w⟩ := (screen_iff v d).mp h
  have p := possible_iff (k:=k) v d
  have r := greedy p ((p U).mpr ⟨B,m,⟨m,t,w⟩,a⟩) l all ord
  let A := Scalar.trim (possible Q (table U k (k+1))) l U
  have e : Dominant rel (fun B => Demand k U B ∧ Q B) A :=
    fun S b => r.2.2 _ ⟨b.1.1,b⟩
  refine ⟨r.2.1,⟨r.2.1.1.2.2,?_⟩,e⟩
  intro T s c
  obtain ⟨i,m,n⟩ := not_subset.mp s.2
  obtain ⟨b,g,y,_⟩ := e T ⟨⟨s.1.trans r.1,(card_le_card s.1).trans r.2.1.1.2.1,c⟩,
    d _ _ s.1 r.2.1.2⟩ i m n
  exact y (s.1 g)

def free (P : Collection) (S : Mask) := ¬ (conflicts P S).Nonempty
instance (P) : DecidablePred (free P) := by intro S; unfold free; infer_instance

def toTarget (A S : Mask) := yes S A = true
instance (A) : DecidablePred (toTarget A) := by intro S; unfold toTarget; infer_instance

theorem free_down (P : Collection) : Down (free P) :=
  fun _ _ h t => conflicts_free.mpr fun w => conflicts_free.mp t (w.trans (sub_leads h))

theorem target_down (A : Mask) : Down (toTarget A) :=
  fun _ _ h t => yes_iff.mpr ((sub_leads h).trans (yes_iff.mp t))

def lowest (M : List Col) (P : Collection) (U : Mask) :=
  Scalar.trim (possible (free P) M) (U.sort (· ≥ ·)) U

def strongest (M : List Col) (A U : Mask) :=
  Scalar.trim (possible (toTarget A) M) (U.sort (· ≤ ·)) U

end Erdos1189.Row
