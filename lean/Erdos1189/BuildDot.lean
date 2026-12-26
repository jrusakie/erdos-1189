import Erdos1189.KrylovProjection
import Erdos1189.SignalChoose
namespace Erdos1189.Synthesis
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}
open Tape Erdos1189.Indicator Erdos1189.Krylov
variable {F G : ℕ → Index → ℚ}
open Erdos1189.Register
variable {X Y V R : Device} {P₀ Q₀ : Readout}

/-! Inner products cost only local contractions. A coordinate list is
used for the correctness proof of the split and is absent from the rule. -/

variable {α : Type}

def mix (X : Machine ℚ α) (t : ℚ) (Y : Machine ℚ α) := plus X (times (fixed t) Y)

def sumExponents (r : ℕ) (X : Device) : Readout :=
  Register.fold X (fun _ _ => range (r+1)) (fun _ s e => (s,e))

def scalar (u : List ℕ) (X Y : Readout) := contract u (times X Y)

def inner (u : List ℕ) (r : ℕ) (X Y : Device) :=
  contract u (sumExponents r (times X Y))

def onSets (u : List ℕ) (X : Readout) (S : ↥u.toFinset.powerset) := score X u (bits S.val)

def onPairs (u : List ℕ) (r : ℕ) (X : Device)
    (p : ↥(u.toFinset.powerset ×ˢ boxAt u r)) := value X u p.val.1 p.val.2

theorem mix_score (d : u.Nodup) (X : Machine ℚ α) (t : ℚ) (Y : Machine ℚ α) (a : ℕ → α) :
    score (mix X t Y) u a = score X u a + t * score Y u a := by
  rw [mix,plus_score,times_score,fixed_score d]

theorem mix_value (d : u.Nodup) (X : Device) (t : ℚ) (Y : Device) (S : Mask) (e : Index) :
    value (mix X t Y) u S e = value X u S e + t * value Y u S e :=
  mix_score d _ _ _ _

theorem sum_score (d : u.Nodup) (X : Device) (r : ℕ) (S : Mask) :
    score (sumExponents r X) u (bits S) = ∑ e ∈ boxAt u r, value X u S e := by
  rw [sumExponents,fold_score _ _ _ _ d]
  rfl

theorem scalar_sum (d : u.Nodup) (X Y : Readout) :
    scalar u X Y = ∑ S ∈ u.toFinset.powerset, score X u (bits S) * score Y u (bits S) := by
  simp only [scalar,contract_sum d,times_score]

theorem inner_sum (d : u.Nodup) (r : ℕ) (X Y : Device) :
    inner u r X Y = ∑ S ∈ u.toFinset.powerset, ∑ e ∈ boxAt u r,
      value X u S e * value Y u S e := by
  simp only [inner,contract_sum d,sum_score d,value,times_score]

theorem scalar_dot (d : u.Nodup) (X Y : Readout) :
    scalar u X Y = ∑ S, onSets u X S * onSets u Y S := by
  rw [scalar_sum d]
  exact sum_attach _ _ |>.symm

theorem inner_dot (d : u.Nodup) (r : ℕ) (X Y : Device) :
    inner u r X Y = ∑ z, onPairs u r X z * onPairs u r Y z := by
  rw [inner_sum d,←sum_product']
  exact sum_attach _ _ |>.symm

theorem boxBound (u : List ℕ) (r : ℕ) : (boxAt u r).card ≤ (r+1)^u.length := by
  unfold boxAt
  induction u with
  | nil => simp [opts]
  | cons i u ih =>
    rw [opts,List.length_cons,pow_succ']
    refine card_image_le.trans ?_
    rw [card_product,card_range]
    exact Nat.mul_le_mul_left _ ih

end
end Erdos1189.Synthesis
