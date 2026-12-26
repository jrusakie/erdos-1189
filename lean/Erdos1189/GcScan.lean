import Erdos1189.GcFork
import Erdos1189.GcGuard

namespace Erdos1189.Fixed.Gc
open Finset Grid
open scoped Classical

variable {k n p r : ℕ} {D O P Q H B : Mask} {o : Option ℕ}
    {a : Grid.Choice} {F : Votes} {v : Bool}

/-! On a fixed list try only the no-deletion flag first. On success
a second pass can return *all* flags. No equality on functions. -/

def vote (k n : ℕ) (D : Mask) (F : Votes) :=
  centered k D (fun a => Ga.score n (fun _ => true) D a F) ∪ routed k n D F

theorem mem_vote :
    o ∈ vote k n D F ↔
      (∃ c ∈ centerKeys k D, ∃ a ∈ safeMarks k D c, o ∈ F ∧ Solves (range n) (kept D o) a) ∨
      o ∈ routed k n D F := by
  simp [vote,centered_eq,Ga.score_eq]

theorem vote_iff (f : F ⊆ probes D) :
    o ∈ vote k n D F ↔ o ∈ F ∧ o ∈ guardedFlags k D (range n) := by
  rw [mem_vote]
  constructor
  · rintro (⟨c,m,a,h,u,s⟩|r)
    · exact ⟨u,mem_union_left _ (mem_biUnion.mpr ⟨c,m,mem_biUnion.mpr ⟨a,h,
        mem_answers.mpr ⟨f u,s⟩⟩⟩)⟩
    obtain ⟨v,q⟩ := routed_ok f r
    exact ⟨v,mem_union_right _ q⟩
  rintro ⟨g,h⟩
  rw [guarded_eq] at h
  obtain ⟨a,ha,sol,t⟩ := separate_total (scanOn_iff.mp h)
  rcases Erdos1189.Fixed.dichotomy k D a with ⟨c,u⟩|r
  · obtain ⟨hc,e,he,v⟩ := center_batch ha u
    have q : separated D (narrow D a) :=
      separated_restrict t Subset.rfl (fun _ m => narrow_on a m)
    have z : narrow D a ∈ valMarks k D (narrow (pieces k D) c) := by
      rw [valMarks_eq]
      exact mem_biUnion.mpr ⟨e,he,v⟩
    exact .inl ⟨_,hc,_,mem_safeMarks.mpr ⟨q,z⟩,g,
      lift_hits Subset.rfl (fun _ m => narrow_on a m) sol⟩
  exact .inr (routed_full g ha sol r)

def test (k : ℕ) (D : Mask) :=
  let n := period D
  if none ∈ vote k n D {none} then vote k n D (probes D) else ∅

theorem test_eq : test = safeScan := by
  funext k D
  have g : ({none} : Votes) ⊆ probes D := singleton_subset_iff.mpr (probe_none D)
  simp only [test,safeScan,ready_iff,vote_iff g,mem_singleton,true_and]
  split
  · ext o
    rw [vote_iff Subset.rfl, and_iff_right_of_imp]
    intro h
    rw [guarded_eq] at h
    exact (scanOn_iff.mp h).1
  · rfl

theorem test_ok : FixedTest test := by rw [test_eq]; exact safe_ok

end Erdos1189.Fixed.Gc
