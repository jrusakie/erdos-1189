import Erdos1189.SearchSelect
namespace Erdos1189.Search
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t M : List Index} {H : Finset Index} {P : Collection}

/-! The same oracle searches a whole stock or one exact support. -/

variable {w : Index → R} {full : Bool}

def alphabet (r : ℕ) (full : Bool) (_ : ℕ) :=
  (List.range (r+2)).filter (fun n => decide (full = true → n ≠ 0))

def failure (P : Collection) (U : Mask) (k r : ℕ) (w : Index → R)
    (full : Bool) (e : Index) :=
  e ∈ ledger U k r ∧ (full = true → e.support = U) ∧
  unblocked P e.support ∧ amountDue r w e ≠ target R e

theorem iff_failure :
    errorAt P (period U) k r w (alphabet r full) (U.sort (· ≤ ·)) e ↔
      failure P U k r w full e := by
  simp only [errorAt,spells,Tape.opts_iff (sort_nodup _ _),alphabet,sort_toFinset,mem_sort,
    List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq,Nat.lt_succ_iff,
    eligible,failure,entry_iff,On,Valid]
  constructor
  · rintro ⟨⟨s,a⟩,⟨h,i,v⟩,q⟩
    exact ⟨⟨⟨s,h⟩,fun i m => (a i m).1,i⟩,
      fun t => Subset.antisymm s (fun j m => Finsupp.mem_support_iff.mpr ((a j m).2 t)),v,q⟩
  rintro ⟨⟨⟨s,h⟩,a,i⟩,g,v,q⟩
  refine ⟨⟨s,fun j m => ⟨a j m,fun t => Finsupp.mem_support_iff.mp ?_⟩⟩,⟨h,i,v⟩,q⟩
  rwa [g t]

variable [DecidableEq R]

def query (P : Collection) (U : Mask) (k r : ℕ) (M : List Index) (w : Index → R)
    (full : Bool) :=
  select P (period U) k r M w (alphabet r full) (U.sort (· ≤ ·))

theorem safe (m : listsAll M w) (t : query P U k r M w full = none) :
    ∀ e, ¬failure P U k r w full e :=
  fun _ j => stop (sort_nodup _ _) m t _ (iff_failure.mpr j)

theorem found (m : listsAll M w) (t : query P U k r M w full = some e) :
    failure P U k r w full e ∧ ∀ b, failure P U k r w full b → e.support.card ≤ b.support.card := by
  obtain ⟨a,g⟩ := least (sort_nodup _ _) m t
  exact ⟨iff_failure.mp a,fun _ j => g _ (iff_failure.mpr j)⟩

theorem confirms_all (m : listsAll M w) (t : query P U k r M w false = none) :
    confirms k r U P w := by
  intro b g q
  exact Classical.byContradiction fun z => safe m t _ ⟨g,by simp,q,z⟩

end Erdos1189.Search
