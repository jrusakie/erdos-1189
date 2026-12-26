import Erdos1189.TapeWord
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}
open Erdos1189.Register

/-! Plain letter machines for unsupported degree, charge, and the origin. -/

def detector (k L l : ℕ) : Plain k :=
  if f : 0 < l then
    let _ : NeZero l := ⟨f.ne'⟩
    remainder l (fun (i a : ℕ) => ((a*(L/i) : ℕ) : ZMod l))
      (fun z => if z ≠ 0 then 1 else 0)
  else Register.zero _ _

theorem detector_score (d : u.Nodup) (s : e.support ⊆ u.toFinset)
    {l : ℕ} (f : 0 < l) (k L : ℕ) :
    score (detector k L l) u e = if ¬l ∣ load L e then 1 else 0 := by
  have : NeZero l := ⟨f.ne'⟩
  have h : load L e = ∑ i ∈ u.toFinset, e i * (L/i) :=
    Finsupp.sum_of_support_subset e s _ (by simp)
  simp only [detector,dite_eq_left f,remainder_score _ _ _ _ d,←Nat.cast_sum,
    ZMod.natCast_eq_zero_iff,Ne,h]

theorem detector_width {l : ℕ} (f : 0 < l) (k L : ℕ) : width (detector k L l) = l := by
  have : NeZero l := ⟨f.ne'⟩
  rw [detector,dite_eq_left f]
  exact remainder_width _ _ _

def outlier (k : ℕ) (u : List ℕ) : Plain k :=
  let L := period u.toFinset
  total (fun p => detector k L (component L p)) (L.primeFactors.sort (· ≤ ·))

def excess (k l : ℕ) : Plain k :=
  Register.count (fun _ a => a ≠ 0) l (fun y => if k < y then 1 else 0)

def faults (k : ℕ) (u : List ℕ) := plus (outlier k u) (excess k u.length)

theorem support_on [DecidablePred (fun i => e i ≠ 0)] (s : e.support ⊆ u.toFinset) :
    u.toFinset.filter (fun i => e i ≠ 0) = e.support := by
  ext i
  rw [mem_filter,←Finsupp.mem_support_iff]
  exact and_iff_right_of_imp fun t => s t

theorem outlier_score (d : u.Nodup) (l : u.toFinset = stock k x) (s : e.support ⊆ u.toFinset) :
    score (outlier k u) u e = ((wrong u.toFinset e).card : FieldAt k) := by
  unfold outlier
  rw [total_score _ _ _ (sort_nodup _ _),sort_toFinset,wrong,←sum_boole]
  exact sum_congr rfl fun p t => detector_score d s (small_components l t).2.1 _ _

theorem fault_score (d : u.Nodup) (l : u.toFinset = stock k x) (s : e.support ⊆ u.toFinset) :
    score (faults k u) u e = fault k u.toFinset e := by
  rw [faults,plus_score,outlier_score d l s,excess,count_score _ _ d,fault]
  have t := @support_on u e (fun j => Classical.propDecidable _) s
  rw [t]
  split <;> simp

def atOrigin (k : ℕ) : Plain k := allOf _ (fun _ n => n = 0)

theorem target_score (k : ℕ) (s : e.support ⊆ u.toFinset) :
    score (atOrigin k) u e = target (FieldAt k) e := by
  have t : (∀ i ∈ u, e i = 0) ↔ e = 0 := by
    refine ⟨fun h => ext_index s (by simp) h,fun a => ?_⟩
    simp [a]
  simp [atOrigin,all_score,t,target]

end
end Erdos1189.Tape
