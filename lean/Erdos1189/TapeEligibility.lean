import Erdos1189.TapeModulus
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}
open Erdos1189.Register

/-! Mask the allowed decorations by regular tests. -/

def confined (k : ℕ) : Decorated k :=
  allOf _ (fun _ a => a.2.1 ≠ 0 → a.1 ≠ 0)

def escapes (k : ℕ) (A : Mask) : Decorated k :=
  plus (allOf _ (fun _ _ => True))
    (minus (allOf _ (fun i a => a.2.1 ≠ 0 → i ∈ A)))

def howMany (k l : ℕ) (p : ℕ → Prop) : Decorated k :=
  Register.count (fun _ a => a.2.1 ≠ 0) l (fun s => if p s then 1 else 0)

def gate (k x l : ℕ) (A : Mask) :=
  times (confined k)
    (plus (times (howMany k l (· < k)) (escapes k A)) (times (howMany k l (· = k)) (used k x)))

theorem inside (s : c.support ⊆ u.toFinset) (A : Mask) :
    (∀ i ∈ u, c i ≠ 0 → i ∈ A) ↔ c.support ⊆ A :=
  ⟨fun g i h => g i (List.mem_toFinset.mp (s h)) (Finsupp.mem_support_iff.mp h),
   fun g _ _ h => g (Finsupp.mem_support_iff.mpr h)⟩

theorem confined_score (k : ℕ) (s : c.support ⊆ u.toFinset) (e z : Index) :
    score (confined k) u (letters e c z) = if c.support ⊆ e.support then 1 else 0 := by
  have h : (∀ i ∈ u, c i ≠ 0 → e i ≠ 0) ↔ c.support ⊆ e.support := by
    simpa only [Finsupp.mem_support_iff] using inside s e.support
  simp only [confined,all_score,letters,h]

theorem escapes_score (k : ℕ) (s : c.support ⊆ u.toFinset) (e z : Index) (A : Mask) :
    score (escapes k A) u (letters e c z) = if ¬c.support ⊆ A then 1 else 0 := by
  simp [escapes,plus_score,minus_score,all_score,letters,inside s A]
  split <;> simp

theorem howMany_score (k : ℕ) (p : ℕ → Prop) (s : c.support ⊆ u.toFinset)
    (d : u.Nodup) (e z : Index) :
    score (howMany k u.length p) u (letters e c z) = if p c.support.card then 1 else 0 := by
  rw [howMany,count_score _ _ d]
  exact congrArg (fun F : Mask => if p F.card then (1:FieldAt k) else 0)
    (@support_on u c (fun j => Classical.propDecidable _) s)

theorem gate_score (k : ℕ) (s : c.support ⊆ u.toFinset)
    (d : u.Nodup) (i : x ∈ u) (e z : Index) (A : Mask) :
    score (gate k x u.length A) u (letters e c z) =
    if c.support ⊆ e.support ∧ rule k x A c.support then 1 else 0 := by
  rw [gate,times_score,confined_score k s,plus_score,times_score,times_score,
    escapes_score k s,howMany_score k _ s d,howMany_score k _ s d,used_score k i]
  by_cases b : c.support ⊆ e.support
  · rcases lt_trichotomy c.support.card k with l|l|l
    · simp [rule,b,l,l.ne]
    · simp [rule,b,l]
    simp [rule,b,l.ne',not_lt.mpr l.le]
  simp [b]

end
end Erdos1189.Tape
