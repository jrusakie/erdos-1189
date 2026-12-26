import Erdos1189.DigitSum

namespace Erdos1189.Transport.Digits
open Finset Grid
variable {V S T U : Mask} {k d t : ℕ} {R Q : Needs} {n a b : Counts}

instance (V Q a) : Decidable (satisfies V Q a) := by unfold satisfies; infer_instance

def run (V : Mask) : ℕ → Counts → Needs → Needs → ℕ → Bool
  | 0,_,R,Q,k => decide (k = 0 ∧ satisfies V R 0 ∧ satisfies V Q 0)
  | t+1,n,R,Q,k => decide (∃ S ∈ V.powerset, ∃ T ∈ V.powerset, valid V n k S T ∧
        run V t (rest S T n) (nextQ S R) (nextQ T Q) ((k-S.card)/2) = true)

theorem run_iff (b : ∀ i ∈ V, n i < 2 ^ t) :
    run V t n R Q k = true ↔ Fits V n R Q k := by
  induction t generalizing n R Q k with
  | zero =>
    rw [run,decide_eq_true_iff]
    constructor
    · rintro ⟨rfl,z,v⟩
      exact ⟨0,0,fun i m => by simpa using (Nat.lt_one_iff.mp (b i m)).symm,by simp,z,v⟩
    · rintro ⟨a,c,g,e,r,q⟩
      have z (i) (m : i ∈ V) : a i = 0 ∧ c i = 0 := by
        have := g i m
        have h := b i m
        rw [pow_zero] at h
        omega
      refine ⟨e.symm.trans (sum_eq_zero (fun i m => (z i m).1)),
        sat_congr (fun i m => (z i m).1) r,sat_congr (fun i m => (z i m).2) q⟩
  | succ t ih =>
    rw [run,decide_eq_true_iff,halve]
    refine exists_congr fun S => and_congr_right fun _ => exists_congr fun T =>
      and_congr_right fun _ => and_congr_right fun _ => ih ?_
    intro i m
    have := b i m
    rw [pow_succ] at this
    unfold rest
    omega

end Erdos1189.Transport.Digits
