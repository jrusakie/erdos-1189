import Erdos1189.FqResult
import Erdos1189.FdEffort

namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

open Filter

variable {k x n j q L : ℕ} {S A D H : Mask} {c : Piece → ℕ}
    {a : Grid.Choice} {o : Option ℕ}

/-! The search code has no batch indices. Its charge allows a
second pass to recover all flags, only after the list wins. -/
def safeRun (k : ℕ) : Report := if 5 ≤ k then loop safeScan k (3 * 2^(k-3)) 1 else (none,0)

theorem run_same (k : ℕ) : safeRun k = fixedRun k := by rw [safeRun,safe_eq,fixedRun]

theorem safe_returns (l : 5 ≤ k) :
    ∃ A, (safeRun k).1 = some A ∧ IsIrreducibleCoveringSet A ∧ A.card = k ∧
      IsLeast (largestModulus k) (Transport.Direct.height A) ∧
        Transport.Direct.height A = (erdos_1189.parts.ii.answer k).1 := by
  rw [run_same]
  exact fixed_returns l

theorem safe_saving (q L : ℕ) :
    ∀ᶠ k : ℕ in atTop, L*(safeRun k).2.card < (Shell.stock k-q).choose k := by
  simp only [run_same]
  exact fixed_saving q L

def onePass (k : ℕ) (D : Mask) :=
  (∑ c ∈ centerKeys k D, (safeMarks k D c).card) + forkVisits k D

def safeLoad (k : ℕ) (D : Mask) :=
  onePass k D + if ready k D (range (period D)) then onePass k D else 0

def safeEffort (k : ℕ) := ((safeRun k).2.map (safeLoad k)).sum

theorem passes (k : ℕ) (D : Mask) : safeLoad k D ≤ 2 * load k D := by
  have t : (∑ c ∈ centerKeys k D, (safeMarks k D c).card) ≤ centerVisits k D := by
    refine sum_le_sum fun c _ => ?_
    have s : safeMarks k D c ⊆ valMarks k D c := fun _ h => (mem_safeMarks.mp h).2
    rw [valMarks_eq] at s
    exact (card_le_card s).trans card_biUnion_le
  rw [safeLoad,load,tracedScan_card]
  split <;> unfold onePass <;> omega

theorem safe_le (k : ℕ) : safeEffort k ≤ 2*effort k := by
  rw [safeEffort,run_same,effort]
  generalize (fixedRun k).2 = S
  induction S using Multiset.induction_on with
  | empty => simp
  | cons D S ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,mul_add]
    exact Nat.add_le_add (passes k D) ih

theorem safe_visits :
    ∃ b : ℕ, 0 < b ∧ ∀ D : ℕ, ∀ᶠ k : ℕ in atTop,
      (safeEffort k * D^k)^b * (Nat.log 2 k)^k ≤ k.factorial^b := by
  obtain ⟨b,t,g⟩ := visit_saving
  refine ⟨b,t,fun D => ?_⟩
  filter_upwards [g (2*D),eventually_gt_atTop 0] with k v p
  refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ?_ b)) v
  rw [mul_pow,←mul_assoc]
  apply Nat.mul_le_mul_right
  exact (safe_le k).trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_self_pow p.ne' _))

end
end Erdos1189.Fixed
