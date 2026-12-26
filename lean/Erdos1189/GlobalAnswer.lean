import Erdos1189.GlobalCheck
import Erdos1189.Unbranched
namespace Erdos1189.Global
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep Erdos1189.Adaptive
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open Transport Transport.Direct
variable {y : ℕ} {w : Index → FieldAt k} {F : Collection}

/-! Two stopping rules. The first is a complete test for the existence
of any simultaneous record at the proposed depth. The second stops at
the first size-k winner and needs only the earlier short winners. -/

theorem catalogue (a : positives (execute k x r (k+1))) :
    (execute k x r (k+1)).2 = none ∧
    ∃ w, record k x r (execute k x r (k+1)).1 w := by
  have g := (accepted (.inr a)).2
  cases t : (execute k x r (k+1)).2 with
  | none => rw [t] at g; exact ⟨rfl,g⟩
  | some A =>
    rw [t] at g
    obtain ⟨_,l,h,_⟩ := g.1
    omega

theorem at_depth (k x r : ℕ) :
    adequate k x r ↔ positives (execute k x r (k+1)) :=
  ⟨fun a => sufficient a _,fun a => ⟨_,(catalogue a).2⟩⟩

theorem print (a : adequate k x r) :
    ∃ B, test (FieldAt k) (Sweep.stock k x) k r (execute k x r (k+1)).1 = .ok B ∧
      record k x r (execute k x r (k+1)).1 (weight B) := by
  obtain ⟨w,p,g⟩ := (catalogue (sufficient a _)).2
  have t := test_ok (FieldAt k) (Sweep.stock k x) k r (execute k x r (k+1)).1
  cases v : test (FieldAt k) (Sweep.stock k x) k r (execute k x r (k+1)).1 with
  | error A => rw [v] at t; exact False.elim (incompatible t g)
  | ok B => rw [v] at t; exact ⟨B,rfl,p,t⟩

theorem available (p : IsIrreducibleCoveringSet S) (e : S.card = k) (h : height S ≤ x) :
    suitable k x k S :=
  ⟨present p e.le (fun _ m => (below_height m).trans h),e.le,e.ge,p⟩

theorem read (q : adequate k x r ∨ positives (execute k x r k)) :
    Reached k x (execute k x r k).2 := by
  obtain ⟨l,g⟩ := accepted q
  cases t : (execute k x r k).2 with
  | none =>
    rw [t] at g
    obtain ⟨w,d⟩ := g
    rintro n ⟨A,p,e,u⟩
    by_contra! h
    have a := available p e (((at_height p.1.nonempty).unique u).le.trans h)
    have m := (certify d A).mpr ⟨a.1,e.le,p⟩
    exact e.not_lt (l A m).2.2.1
  | some S =>
    rw [t] at g
    obtain ⟨⟨b,v,y,p⟩,s⟩ := g
    have e := le_antisymm v y
    have c := height_le (fun _ m => (mem_Icc.mp (mem_filter.mp (b m)).1).2)
    refine ⟨p,e,c,⟨S,p,e,at_height p.1.nonempty⟩,?_⟩
    rintro i ⟨A,w,z,o⟩
    have a := (at_height w.1.nonempty).unique o
    rw [←a]
    rcases le_total (height A) x with h|h
    · exact s A (available w z h)
    exact c.trans h

def decideBox (k x : ℕ) := (execute k x (k+1) k).2

def solve (k : ℕ) := Row.via decideBox k

theorem reaches (k x : ℕ) : Reached k x (decideBox k x) :=
  read (.inl (enough k x))

theorem exact : Row.Correct decideBox := by
  constructor
  · intro k x
    have a := reaches k x
    cases t : decideBox k x with
    | none =>
      rw [t] at a
      cases g : orders k x k with
      | none => rfl
      | some n =>
        obtain ⟨l,e⟩ := (orders_iff (le_refl k)).mp g
        exact ((a n l.1).not_ge e).elim
    | some A =>
      rw [t] at a
      obtain ⟨_,_,u,l⟩ := a
      exact ((orders_iff (le_refl k)).mpr ⟨l,u⟩).symm
  intro k x A t
  have a := reaches k x
  rw [t] at a
  exact ⟨a.1,a.2.1⟩

theorem returns (h : 5 ≤ k) :
    ∃ S, solve k = some S ∧ IsIrreducibleCoveringSet S ∧ S.card = k ∧
      IsLeast (largestModulus k) (height S) ∧ height S = (erdos_1189.parts.ii.answer k).1 :=
  exact.result h

end Erdos1189.Global
