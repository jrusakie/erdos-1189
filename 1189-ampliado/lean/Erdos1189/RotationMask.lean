import Erdos1189.RotationErase
namespace Erdos1189.Rotation
open Finset Erdos1189.Register Erdos1189.Grid
open Erdos1189.Orbit
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A : Finset ℕ} {a z g : ℕ → ℕ}
    {F : Machine K ℕ → Machine K ℕ} {M N : Machine K ℕ}

/-! The program over the binary alphabet is now the exact indicator,
including degree. It works in any characteristic. -/

def exactSize (K : Type) [Field K] (u : List ℕ) (k : ℕ) :=
  Register.count (fun (_ : ℕ) (t : ℕ) => t ≠ 0) u.length (fun j => showBit K (j = k))

def indicator (F : Machine K ℕ → Machine K ℕ) (u : List ℕ) (k : ℕ) :=
  times (essential F (positiveRows F u) u.reverse) (exactSize K u k)

theorem decide_size (d : u.Nodup) (s : S ⊆ u.toFinset) (k : ℕ) :
    score (exactSize K u k) u (Indicator.bits S) = showBit K (S.card = k) := by
  rw [exactSize,count_score _ _ d]
  congr 3
  ext i
  simp [Indicator.bits]
  exact fun q => List.mem_toFinset.mp (s q)

theorem reads_all (f : faithful u k F) (d : u.Nodup) (v : legal u)
    (s : S ⊆ u.toFinset) :
    score (indicator F u k) u (Indicator.bits S) =
      showBit K (IsIrreducibleCoveringSet S ∧ S.card = k) := by
  rw [indicator,times_score,decide_size d s]
  by_cases b : S.card = k
  · have e : Indicator.bits S = encode S (fun _ => 0) := by
      funext i
      simp [Indicator.bits,encode]
    rw [e,←evalAt,critical f d v s b.le,and_bit]
  simp [showBit,b]

theorem nonzero_bit (P : Prop) : showBit K P ≠ 0 ↔ P := by
  by_cases e : P <;> simp [showBit,e]

theorem live (f : faithful u k F) (d : u.Nodup) (v : legal u)
    (s : S ⊆ u.toFinset) :
    score (indicator F u k) u (Indicator.bits S) ≠ 0 ↔
      IsIrreducibleCoveringSet S ∧ S.card = k := by
  rw [reads_all f d v s,nonzero_bit]

end
end Erdos1189.Rotation
