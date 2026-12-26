import Erdos1189.GlobalGreedy
import Erdos1189.DiagonalValue
namespace Erdos1189.Global
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep Erdos1189.Adaptive
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open Transport Transport.Direct
variable {y : ℕ} {w : Index → FieldAt k} {F : Collection}

/-! Parameter j is the first acceptable size. The case j=k finds a
minimizer and stops, while j=k+1 learns the whole catalogue. The
empty set as a positive output is a rejection signal, never accepted. -/

abbrev Report := Collection × Option Mask

def learn (k x r j : ℕ) : ℕ → Collection → Report
  | 0,P => (P,some ∅)
  | n+1,P =>
    if conflict k r P (Sweep.stock k x) then
      let S := first k x r P
      if S.card ≤ k ∧ unblocked P S then
        if j ≤ S.card then (P,some S) else learn k x r j n (insert S P)
      else (P,some ∅)
    else (P,none)

def execute (k x r j : ℕ) :=
  learn k x r j (2^(Sweep.stock k x).card+1) ∅

def positives (y : Report) :=
  (∀ T ∈ y.1, IsCoveringSet T) ∧ (∀ T ∈ y.2, IsCoveringSet T)

def learned (k x j : ℕ) (P : Collection) :=
  ∀ T ∈ P, T ⊆ Sweep.stock k x ∧ T.card ≤ k ∧ T.card < j ∧ IsIrreducibleCoveringSet T

def suitable (k x j : ℕ) (S : Mask) :=
  S ⊆ Sweep.stock k x ∧ S.card ≤ k ∧ j ≤ S.card ∧ IsIrreducibleCoveringSet S

def finalState (k x r j : ℕ) (y : Report) :=
  learned k x j y.1 ∧ match y.2 with
    | none => ∃ w, record k x r y.1 w
    | some S => suitable k x j S ∧ ∀ T, suitable k x j T → height S ≤ height T

theorem positive_of (l : learned k x j P) : Sweep.positive (Sweep.stock k x) k P := by
  refine ⟨fun T m => ⟨(l T m).1,(l T m).2.1,(l T m).2.2.2.1⟩,?_⟩
  exact fun T m A t d => (l A t).2.2.2.2 _ d (l T m).2.2.2.1

theorem open_of (l : learned k x j P) (a : suitable k x j S) :
    opportunity k P S := by
  refine ⟨a.2.1,fun T m b => ?_,a.2.2.2.1⟩
  have t := l T m
  exact a.2.2.2.2 _ ⟨b,fun y => (not_le_of_gt t.2.2.1) (a.2.2.1.trans
    (card_le_card y))⟩ t.2.2.2.1

theorem yes (l : learned k x j P) (t : conflict k r P (Sweep.stock k x))
    (p : opportunity k P (first k x r P)) (e : j ≤ (first k x r P).card) :
    finalState k x r j (P,some (first k x r P)) := by
  obtain ⟨a,b⟩ := confirmed t p
  exact ⟨l,⟨(greed t).1.1,p.1,e,a⟩,fun T d => b T d.1 (open_of l d)⟩

theorem no (l : learned k x j P) (t : ¬ conflict k r P (Sweep.stock k x)) :
    finalState k x r j (P,none) := by
  rw [conflict,alternative,not_not] at t
  exact ⟨l,t.choose,positive_of l,t.choose_spec⟩

theorem next (l : learned k x j P) (t : conflict k r P (Sweep.stock k x))
    (p : opportunity k P (first k x r P)) (e : ¬ j ≤ (first k x r P).card) :
    learned k x j (insert (first k x r P) P) := by
  intro T m
  rcases mem_insert.mp m with rfl|b
  · exact ⟨(greed t).1.1,p.1,not_le.mp e,(confirmed t p).1⟩
  exact l T b

end Erdos1189.Global
