import Erdos1189.Scalar

/-! A single support by self-reduction. The predicate is specified by
existence of a witness inside the argument, with no monotonicity needed
of the witness property itself. -/
namespace Erdos1189.Grid.Scalar
open Finset
variable {H G U V A B : Mask} {k a b : ℕ}
variable {Q : Mask → Prop} [DecidablePred Q] {R : Mask → Prop}

def trim (Q : Mask → Prop) [DecidablePred Q] : List ℕ → Mask → Mask
  | [], U => U
  | d :: l, U =>
    if Q (U.erase d) then trim Q l (U.erase d)
    else trim Q l U

theorem trim_ok {l : List ℕ} (spec : ∀ D, Q D ↔ ∃ A ⊆ D, R A)
    (h : Q U) (forced : ∀ A ⊆ U, R A → ∀ d ∈ U, d ∉ l → d ∈ A) :
    trim Q l U ⊆ U ∧ R (trim Q l U) := by
  induction l generalizing U with
  | nil =>
    obtain ⟨A,s,w⟩ := (spec _).mp h
    have e := Subset.antisymm s (fun {d} md => forced A s w d md (by simp))
    exact ⟨Subset.rfl,e ▸ w⟩
  | cons d l ih =>
    rw [trim]
    split
    · obtain ⟨s,w⟩ := ih ‹_› (fun A sub w a m na =>
        forced A (sub.trans (erase_subset _ _)) w a (mem_of_mem_erase m)
          (by simp only [List.mem_cons,not_or]; exact ⟨(mem_erase.mp m).1,na⟩))
      exact ⟨s.trans (erase_subset _ _),w⟩
    · rename_i no
      refine ih h (fun A sub w a m na => ?_)
      by_cases eq : a = d
      · subst a
        exact Classical.byContradiction fun n => no
          ((spec _).mpr ⟨A,subset_erase.mpr ⟨sub,n⟩,w⟩)
      · exact forced A sub w a m (by simp [eq,na])

def one (Q : Mask → Prop) [DecidablePred Q] (U : Mask) :=
  trim Q (U.sort (· ≤ ·)) U

theorem one_ok (spec : ∀ D, Q D ↔ ∃ A ⊆ D, R A) (h : Q U) :
    one Q U ⊆ U ∧ R (one Q U) :=
  trim_ok spec h (fun _ _ _ a ma n => False.elim (n (by simpa using ma)))

def locate (H U : Mask) (k : ℕ) := one (fun D => localTest H D k) U

theorem locate_ok (h : localTest H U k) :
    locate H U k ⊆ U ∧ (locate H U k).card ≤ k ∧ Possible H (locate H U k) :=
  one_ok (Q:=fun D => localTest H D k) (R:=fun A => A.card ≤ k ∧ Possible H A)
    (fun _ => local_iff) h

def clash (H G U V : Mask) (a b : ℕ) := locate H U a ∩ locate G V b

theorem clash_sub (l : localTest H U a) (r : localTest G V b) :
    clash H G U V a b ⊆ U ∩ V :=
  inter_subset_inter (locate_ok l).1 (locate_ok r).1

end Erdos1189.Grid.Scalar
