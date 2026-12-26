import Erdos1189.PackedOptimal
namespace Erdos1189.Packed
open Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}
variable {F : Device → Device} {P : Readout → Readout} {M N : Readout}

/-! Recover the marks from the compressed partial projections.
Neither the support nor its chosen marking depends on a choice
of bases inside any compression. -/

variable {C : Passes}

def availableAt (F : Device → Device) (u : List ℕ) (ξ : ℂ) (S : Mask)
    (w : List ℕ) (a : ℕ → ℕ) (i : ℕ) :=
  (range i).filter fun t => evaluate u ξ (projected F u w) S (vary i a t) = 1

def step (F : Device → Device) (u : List ℕ) (ξ : ℂ) (S : Mask)
    (w : List ℕ) (a : ℕ → ℕ) (i : ℕ) :=
  let D := availableAt F u ξ S w a i
  if e : D.Nonempty then D.min' e else 0

def recover (F : Device → Device) (u : List ℕ) (ξ : ℂ) (S : Mask) :
    List ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | [],a => a
  | i::w,a => recover F u ξ S w (vary i a (step F u ξ S w a i))

def marks (A : Passes) (k : ℕ) :=
  let x := ceiling A k
  let u := sites k x
  recover (A.digits k x) u (Complex.exp (2 * Real.pi * Complex.I / period u.toFinset))
    (winner A k) u (fun _ => 0)

theorem same_step (d : u.Nodup) (v : legal u) (f : sound u k x F)
    (s : S ⊆ u.toFinset) (b : S.card ≤ k) (w : List ℕ) (a : ℕ → ℕ) (i : ℕ) :
    step F u ξ S w a i = Orbit.next u ξ S w a i := by
  have y : availableAt F u ξ S w a i = Orbit.choices u ξ S w a i := by
    ext t
    rw [availableAt,Orbit.choices,mem_filter,mem_filter,contracted d v f s b]
  simp only [step,Orbit.next,y]

theorem same_marks (d : u.Nodup) (v : legal u) (f : sound u k x F)
    (s : S ⊆ u.toFinset) (b : S.card ≤ k) (w : List ℕ) (a : ℕ → ℕ) :
    recover F u ξ S w a = Orbit.fill u ξ S w a := by
  induction w generalizing a with
  | nil => rfl
  | cons i w ih => rw [recover,Orbit.fill,same_step d v f s b,ih]

theorem answer (c : certified C) (h : 5 ≤ k) :
    realizes (winner C k) (marks C k) ∧ (winner C k).card = k ∧
    (∀ i ∈ winner C k, ∀ b : ℕ → ℤ, ∃ z : ℤ, ∀ m ∈ (winner C k).erase i, ¬ z ≡ b m [ZMOD m]) ∧
    IsLeast (largestModulus k) (Transport.Direct.height (winner C k)) := by
  obtain ⟨i,t,l⟩ := Orbit.optimal h
  obtain ⟨d,v,y⟩ := site_ok k (heightBound k)
  obtain ⟨_,x,q⟩ := present.mp (Orbit.enough h)
  have f : best k ⊆ (sites k (heightBound k)).toFinset :=
    (Profile.kept i t.le (fun _ m => (Transport.Direct.below_height m).trans
      ((l.2 x).trans q))).trans y
  simp only [marks,same_winner c,same_ceiling c]
  rw [same_marks d v (c _ _).1 f t.le]
  exact Orbit.answer h

end
end Erdos1189.Packed
