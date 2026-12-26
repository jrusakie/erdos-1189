import Erdos1189.IeDigits
import Erdos1189.IbReduce
import Erdos1189.GcScan

namespace Erdos1189.Rapid
open Finset Incidence

open Grid Fixed

variable {n k : ℕ} {D : Mask} {V : Finset (Option ℕ)}

theorem shortcut_iff (h : ∀ i ∈ D, 1 < i) (e : shortcut n D = some V) (o : Option ℕ) :
    o ∈ V ↔ o ∈ probes D ∧ IsCoveringSet (kept D o) := by
  let L := period D
  have b (y : Option ℕ) : kept D y ⊆ D := filter_subset _ _
  have g := reduce_exact (labels_pos (L:=L)) (leaf_exact labels_pos (probes D) n)
    first (univ : Finset (Place L)).card (support L) univ D (kept D) (fun y _ => b y) V e o
  exact g.trans (and_congr_right fun _ => words_iff (period_ne h)
    (fun i a => h i (b o a)) (fun _ m => divides_period (b o m)))

def test (k : ℕ) (D : Mask) :=
  if ∀ d ∈ D, 1 < d then
    match shortcut ((k+1)^6) D with
    | some V => V
    | none => Gc.test k D
  else Gc.test k D

theorem test_eq : test = Gc.test := by
  funext k D
  rw [test]
  split
  next h =>
    split
    next V e =>
      ext o
      rw [shortcut_iff h e]
      cases o with
      | none => simpa only [probe_none,true_and,kept_none] using (Gc.test_ok k D h).1.symm
      | some d => simpa only [probe_some,kept_some] using ((Gc.test_ok k D h).2 d).symm
    rfl
  rfl

end Erdos1189.Rapid
