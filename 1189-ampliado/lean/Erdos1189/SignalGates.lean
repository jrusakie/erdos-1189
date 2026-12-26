import Erdos1189.SignalLetters
namespace Erdos1189.Indicator
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}
open Tape
variable {F G : ℕ → Index → ℚ}
open Erdos1189.Register

/-! Each permission word carries its own degree constraint. -/

def grade (u : List ℕ) (y : ℕ → ℚ) : Readout :=
  Register.count (fun _ a => a = 1) u.length y

theorem grade_score (d : u.Nodup) (s : S ⊆ u.toFinset) (y : ℕ → ℚ) :
    score (grade u y) u (bits S) = y S.card := by
  rw [grade,count_score _ _ d]
  refine congrArg (fun V : Mask => y V.card) ?_
  ext i
  simp only [mem_filter,bit_one]
  exact and_iff_right_of_imp (@s i)

def budget (u : List ℕ) (k : ℕ) : Readout := grade u (fun j => if j ≤ k then 1 else 0)

def cap (u : List ℕ) (k r : ℕ) (M : Device) :=
  test u r (times (reletter (budget u k) (fun _ a => a.1)) M)

def fit : Device := allOf ℚ (fun _ a => a.2 = 0 ∨ a.1 = 1)
def mask (u : List ℕ) (k r : ℕ) (M : Device) := cap u k r (times fit M)

def scan (u : List ℕ) (k : ℕ) (M : Readout) := inspect u (times (budget u k) M)

theorem fit_score (t : e.support ⊆ u.toFinset) (S : Mask) :
    value fit u S e = if e.support ⊆ S then 1 else 0 := by
  rw [value,fit,all_score]
  simp only [letter,bit_one]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h i m
    exact (h i (List.mem_toFinset.mp (t m))).resolve_left (Finsupp.mem_support_iff.mp m)
  intro h i _
  exact or_iff_not_imp_left.mpr fun y => h (Finsupp.mem_support_iff.mpr y)

theorem cap_iff (d : u.Nodup) (k r : ℕ) (M : Device) :
    cap u k r M ↔
    ∀ S ⊆ u.toFinset, S.card ≤ k → ∀ e ∈ boxAt u r, value M u S e = 0 := by
  rw [cap,pair_test d]
  refine forall_congr' fun S => forall_congr' fun s => ?_
  have h (e : Index) : value (times (reletter (budget u k) (fun _ a => a.1)) M) u S e =
      (if S.card ≤ k then 1 else 0) * value M u S e := by
    rw [value,times_score,reletter_score]
    exact congrArg (· * value M u S e) (grade_score d s _)
  by_cases q : S.card ≤ k <;> simp [h,q]

theorem mask_iff (d : u.Nodup) (k r : ℕ) (M : Device) :
    mask u k r M ↔
    ∀ S ⊆ u.toFinset, S.card ≤ k → ∀ e ∈ boxAt u r, e.support ⊆ S → value M u S e = 0 := by
  rw [mask,cap_iff d]
  refine forall_congr' fun S => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun e => forall_congr' fun b => ?_
  rw [value,times_score,←value,←value,fit_score ((mem_boxAt d).mp b).1]
  split <;> simp_all only [one_mul,zero_mul,forall_const,IsEmpty.forall_iff]

theorem scan_iff (d : u.Nodup) (k : ℕ) (M : Readout) :
    scan u k M ↔
    ∀ S ⊆ u.toFinset, S.card ≤ k → score M u (bits S) = 0 := by
  rw [scan,single_test d]
  refine forall_congr' fun S => forall_congr' fun s => ?_
  rw [times_score,budget,grade_score d s]
  by_cases q : S.card ≤ k <;> simp [q]

end
end Erdos1189.Indicator
