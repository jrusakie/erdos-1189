import Erdos1189.IbPack
import Erdos1189.IbSpare

/-! Each pass applies one reduction to the ambient family and to all
requested subfamilies. The induction hypothesis is polymorphic in the
row type, so the equality case can recurse on Option I. -/
namespace Erdos1189.Rapid
open Finset Incidence

theorem reduce_exact {J Y : Type} [DecidableEq J] {D : J → Finset ℕ}
    {F : Finset Y} {leaf : Batch J Y} (v : ∀ j, (D j).Nonempty)
    (good : Exact D F leaf) (pick : ∀ E : Finset J, E.Nonempty → ↥E) (n : ℕ) :
    Exact D F (reduce D pick leaf n) := by
  induction n with
  | zero =>
    intro I inst S U A B sub V e y
    simp only [reduce] at e
    exact good S U A B sub V e y
  | succ n ih =>
    intro I inst S U A B sub V e y
    simp only [reduce] at e
    split at e
    next h =>
      let E := Ib.candidates D S U A
      let j := (pick E h).1
      let R := Ib.users S A j
      obtain ⟨m,le⟩ : j ∈ U ∧ R.card ≤ (D j).card := mem_filter.mp (pick E h).2
      split at e
      next equal =>
        have r := ih (Ib.merged S R) (U.erase j) (Ib.contract R A)
          (fun z => Ib.contract R (B z)) (fun z hz => Ib.contract_mono R (sub z hz)) V e y
        exact r.trans (and_congr_right fun hy => (Ib.contract_win v m (sub y hy) equal).symm)
      next ne =>
        have lt : R.card < (D j).card := lt_of_le_of_ne le ne
        have r := ih S (U.erase j) (A \ R) (fun z => B z \ R)
          (fun z hz => sdiff_subset_sdiff (sub z hz) Subset.rfl) V e y
        exact r.trans (and_congr_right fun hy => (Ib.spare_win v m (sub y hy) lt).symm)
    exact good S U A B sub V e y

end Erdos1189.Rapid

