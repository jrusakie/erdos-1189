import Erdos1189.Small
import Erdos1189.Fresh

/-! Small adversarial controls for the order of the quantifiers.
They are outside the proof of the general answer. -/
namespace Erdos1189.Control
open Finset Grid

def family : Mask := {2,3,6,5,10,15,9,20,60,45,90,36}

def oldMark : Choice
  | 2 | 3 => 1
  | 6 | 5 => 2
  | 10 => 8
  | 15 => 9
  | 9 => 6
  | 60 | 45 => 36
  | 36 => 30
  | _ => 0

def newMark : Choice
  | 60 => 30
  | 90 => 66
  | d => oldMark d

def point : Choice
  | 2 => 3 | 3 => 4 | 6 => 14 | 5 => 12 | 10 => 18 | 15 => 54
  | 9 => 6 | 20 => 120 | 60 => 156 | 45 => 126 | 90 => 90 | 36 => 30
  | _ => 0

theorem private_but_reducible :
    Regular family oldMark ∧ Solves (range (period family)) family oldMark ∧
    (∀ d ∈ family, point d % d = oldMark d ∧
      ∀ e ∈ family.erase d, point d % e ≠ oldMark e) ∧
    Regular (family.erase 36) newMark ∧
    Solves (range (period family)) (family.erase 36) newMark ∧
    IsCoveringSet family ∧ IsCoveringSet (family.erase 36) ∧
    ¬IsIrreducibleCoveringSet family := by
  have v : ∀ i ∈ family, 1 < i := by decide
  have eq : period family = 180 := by decide
  have r : Regular family oldMark := by unfold Regular; decide
  have t : Regular (family.erase 36) newMark := by unfold Regular; decide
  have c : Solves (range (period family)) family oldMark := by
    rw [eq]; unfold Solves; decide +kernel
  have g : Solves (range (period family)) (family.erase 36) newMark := by
    rw [eq]; unfold Solves; decide +kernel
  have w := (period_iff v (erase_subset 36 family)).mp ⟨newMark,t,g⟩
  exact ⟨r,c,by decide,t,g,(period_iff v Subset.rfl).mp ⟨oldMark,r,c⟩,
    w,fun i => (irreducible_iff_deletions.mp i).2 _ (by decide : 36 ∈ family) w⟩

def prefixHoles (a : ℕ) :=
  range 12 \ (ink (range 12) 4 0 ∪ ink (range 12) 12 a)
def completable (a : ℕ) : Prop :=
  ∃ x ∈ range 2, ∃ y ∈ range 3, ∃ z ∈ range 6,
  ∀ w ∈ prefixHoles a, w%2=x ∨ w%3=y ∨ w%6=z
instance (a) : Decidable (completable a) := by unfold completable; infer_instance

theorem equal_counts :
    (prefixHoles 1).card = 8 ∧ (prefixHoles 2).card = 8 ∧
    ¬completable 1 ∧ completable 2 := by decide +kernel

theorem singleton_swap :
    (∀ z : ℤ, ∃ a : ℤ, z ≡ a [ZMOD 2]) ∧ ¬ IsCoveringSet {2} := by
  refine ⟨fun z => ⟨z,Int.ModEq.refl _⟩,fun w => ?_⟩
  obtain ⟨A,s,i⟩ := reduce_to_irreducible w
  exact (by decide : ¬5 ≤ ({2} : Mask).card) ((at_least_five i).trans (card_le_card s))

end Erdos1189.Control
