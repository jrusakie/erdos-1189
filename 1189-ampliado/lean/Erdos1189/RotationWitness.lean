import Erdos1189.RotationMinimum
namespace Erdos1189.Rotation
open Finset Erdos1189.Register Erdos1189.Grid
open Erdos1189.Orbit
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A : Finset ℕ} {a z g : ℕ → ℕ}
    {F : Machine K ℕ → Machine K ℕ} {M N : Machine K ℕ}
open Erdos1189.Transport Erdos1189.Transport.Direct
open Erdos1189.Indicator

/-! Restore the marked word by running the same pivot selector on
the placement program, with absence fixed by the selected support. -/

def allowed (S : Finset ℕ) (i : ℕ) := if i ∈ S then Icc 1 i else {0}

def unmark (a : ℕ → ℕ) (i : ℕ) := a i - 1

def readMarks (K : Type) [Field K] (k x : ℕ) (S : Finset ℕ) :=
  Pivot.assignment (placement (pass K k x) (sites k x)) (allowed S) (sites k x)
    (Pivot.free (allowed S))

def marks (k x : ℕ) (S : Finset ℕ) :=
  unmark ((readMarks Binary k x S).getD (fun _ => 0))

theorem usable (v : legal u) (S : Finset ℕ) (a : ℕ → ℕ) :
    accepts (allowed S) u (encode S a) := by
  intro i t
  have b := Nat.mod_lt (a i) (Orbit.size v t)
  by_cases q : i ∈ S
  · rw [allowed,ite_eq_left q,mem_Icc,encode,ite_eq_left q]
    omega
  simp [allowed,q,encode]

theorem interpreted (h : accepts (allowed S) u a) :
    (∀ i ∈ u, encode S (unmark a) i = a i) ∧ ∀ i ∈ u, i ∈ S → unmark a i < i := by
  have b (i : ℕ) (t : i ∈ u) (r : i ∈ S) : 1 ≤ a i ∧ a i ≤ i := by
    simpa [allowed,r] using h i t
  constructor
  · intro i t
    by_cases q : i ∈ S
    · have r := b i t q
      simp only [encode,q,↓reduceIte,unmark,Nat.mod_eq_of_lt (show a i - 1 < i by omega)]
      omega
    simpa [allowed,encode,q,eq_comm] using h i t
  intro i t m
  have := b i t m
  rw [unmark]
  omega

theorem nonempty_marks (K : Type) [Field K] (s : S ⊆ (sites k x).toFinset)
    (b : S.card ≤ k) (t : IsCoveringSet S) : readMarks K k x S ≠ none := by
  obtain ⟨d,v,_⟩ := site_ok k x
  obtain ⟨a,_,q⟩ := from_integers v s t
  rw [readMarks,ne_eq,Pivot.empty d (Pivot.neutral _)]
  intro h
  have l := h _ (usable v S a)
  exact ((nonzero_bit (K:=K) _).mpr q) ((places (works K k x) v s b a).symm.trans l)

theorem recovered (t : S ∈ RankGap.boxSet k x) :
    realizes S (marks k x S) ∧ ∀ i ∈ S, marks k x S i < i := by
  obtain ⟨e,b,y⟩ := RankGap.mem_boxSet.mp t
  obtain ⟨d,v,r⟩ := site_ok k x
  have s := (Profile.kept e b.le y).trans r
  rw [marks]
  cases p : readMarks Binary k x S with
  | none => exact (nonempty_marks Binary s b.le e.1 p).elim
  | some a =>
    rw [readMarks] at p
    obtain ⟨h,z,_⟩ := Pivot.minimizes d (Pivot.neutral _) p
    obtain ⟨j,l⟩ := interpreted h
    refine ⟨realizes_of v s ?_,fun i m => l i (List.mem_toFinset.mp (s m)) m⟩
    change covers S (unmark a)
    apply (nonzero_bit (K:=Binary) _).mp
    rw [←places (works Binary k x) v s b.le,evalAt,score_ext _ j]
    exact z

end
end Erdos1189.Rotation
