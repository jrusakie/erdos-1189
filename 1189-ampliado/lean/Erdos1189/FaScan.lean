import Erdos1189.FaCenter
import Erdos1189.FaFork

/-! A fixed-list scan for coverage and all single deletions, always with
the period of the full list. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

def scanOn (k : ℕ) (D H : Mask) : Finset (Option ℕ) :=
  centerAnswers k D H ∪ forkAnswers k D H

def scan (k : ℕ) (D : Mask) : Finset (Option ℕ) :=
  scanOn k D (range (period D))

theorem scanOn_iff {k : ℕ} {D H : Mask} {o : Option ℕ} :
    o ∈ scanOn k D H ↔ totalAnswer D H o := by
  rw [scanOn,mem_union,centerAnswers_iff]
  constructor
  · rintro (⟨ho,a,_,ha,_,sol⟩|h)
    · exact ⟨ho,a,ha,sol⟩
    exact fork_sound h
  rintro ⟨ho,a,ha,sol⟩
  rcases Erdos1189.Fixed.dichotomy k D a with ⟨c,hc⟩|hf
  · exact Or.inl ⟨ho,a,c,ha,hc,sol⟩
  exact Or.inr (fork_complete ho ha sol hf)

theorem scan_iff {k : ℕ} {D : Mask} {o : Option ℕ} (valid : ∀ d ∈ D, 1 < d) :
    o ∈ scan k D ↔ o ∈ probes D ∧ IsCoveringSet (kept D o) := by
  rw [scan,scanOn_iff,totalAnswer_period valid]

theorem scan_ok : FixedTest scan := by
  intro k D valid
  refine ⟨?_,fun d => ?_⟩
  · simp [scan_iff valid]
  simp [scan_iff valid]

end
end Erdos1189.Fixed
