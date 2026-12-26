import Erdos1189.SignalProduct
namespace Erdos1189.Indicator
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}
open Tape
variable {F G : ℕ → Index → ℚ}
open Erdos1189.Register

/-! Both directions of the incidence operator are local sums.
No tests on an individual accepted mask occur in the verifier. -/

def sumOf (k : ℕ) (F : ℕ → Device) : Device :=
  times fit (total F (List.range (k*(k+1)+1)))

def forward (M : Device) : Device :=
  Register.fold M (fun _ a => Icc a.2 (a.2+1)) (fun _ a e => (a.1,e))

def backward (r : ℕ) (M : Device) : Device :=
  Register.fold M (fun _ a => stepBack r a.2) (fun _ a b => (a.1,b))

def constantAt (M : Device) : Readout :=
  reletter M (fun _ a => (a,0))

def pin : Device := allOf ℚ (fun _ a => a.2 = 0)

def owed (r : ℕ) (M W : Device) : Device :=
  plus (times pin (plus (fixed 1) (minus (reletter M (fun _ a => (a.1,0))))))
    (minus (backward r W))

theorem sumOf_score (t : e.support ⊆ u.toFinset) (k : ℕ) (S : Mask) (F : ℕ → Device) :
    value (sumOf k F) u S e = signal S k (fun j => value (F j) u S) e := by
  rw [value,sumOf,times_score,←value,fit_score t,total_score _ _ _ List.nodup_range,
    List.toFinset_range,signal,levels]
  split <;> simp [value]

theorem forward_score (d : u.Nodup) (S : Mask) (b : Index) (M : Device) :
    value (forward M) u S b = ∑ e ∈ after u b, value M u S e := by
  rw [value,forward,fold_score _ _ _ _ d]
  rfl

theorem backward_score (d : u.Nodup) (t : e.support ⊆ u.toFinset) (r : ℕ) (S : Mask)
    (M : Device) : value (backward r M) u S e = amountDue r (value M u S) e := by
  rw [value,backward,fold_score _ _ _ _ d]
  exact due d t r (value M u S)

theorem constantAt_score (M : Device) (S : Mask) (u : List ℕ) :
    score (constantAt M) u (bits S) = value M u S 0 := by
  rw [constantAt,reletter_score]
  rfl

theorem pin_score (t : e.support ⊆ u.toFinset) (S : Mask) :
    value pin u S e = if e = 0 then 1 else 0 := by
  rw [value,pin,all_score]
  simp only [letter]
  have h : (∀ i ∈ u, e i = 0) ↔ e = 0 := by
    constructor
    · intro j
      exact ext_index t (by simp) j
    rintro rfl i _
    rfl
  simp only [h]

theorem owed_score (d : u.Nodup) (t : e.support ⊆ u.toFinset) (r : ℕ) (S : Mask)
    (M W : Device) :
    value (owed r M W) u S e = debt r (value W u S) (value M u S 0) e := by
  rw [value,owed,plus_score,times_score,←value,pin_score t,plus_score,fixed_score d,
    minus_score,reletter_score,minus_score,←value,backward_score d t,debt]
  split <;> simp only [one_mul,zero_mul,sub_eq_add_neg]
  rfl

end
end Erdos1189.Indicator
