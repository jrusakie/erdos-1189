import Erdos1189.Gap

namespace Erdos1189.Small
open Finset

def seven : Finset ℕ := {2,3,4,6,9,18,36}
def eight : Finset ℕ := {2,3,4,8,9,18,24,36}
def nine : Finset ℕ := {2,3,4,5,6,10,15,20,30}

def a7 : ℕ → ℕ
  | 3 => 1 | 4 => 3 | 6 => 5 | 18 => 3 | 36 => 33 | _ => 0
def a8 : ℕ → ℕ
  | 3 => 1 | 4 => 3 | 8 => 5 | 18 => 15 | 24 => 17 | 36 => 21 | _ => 0
def a9 : ℕ → ℕ
  | 3 => 1 | 4 => 3 | 6 => 5 | 5 => 4 | 10 => 1 | 15 => 3 | 20 => 5 | 30 => 27 | _ => 0

theorem ok7 : IsCoveringSet seven := by
  apply (Grid.period_iff (U:=seven) (by decide) (Subset.refl _)).mp
  refine ⟨a7,?_,?_⟩
  · unfold Grid.Regular
    decide
  · unfold Grid.Solves
    rw [show period seven = 36 by decide]
    decide +kernel

theorem ok8 : IsCoveringSet eight := by
  apply (Grid.period_iff (U:=eight) (by decide) (Subset.refl _)).mp
  refine ⟨a8,?_,?_⟩
  · unfold Grid.Regular
    decide
  · unfold Grid.Solves
    rw [show period eight = 72 by decide]
    decide +kernel

theorem ok9 : IsCoveringSet nine := by
  apply (Grid.period_iff (U:=nine) (by decide) (Subset.refl _)).mp
  refine ⟨a9,?_,?_⟩
  · unfold Grid.Regular
    decide
  · unfold Grid.Solves
    rw [show period nine = 60 by decide]
    decide +kernel
end Erdos1189.Small
