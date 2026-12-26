import Erdos1189.SignalGates
namespace Erdos1189.Indicator
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}
open Tape
variable {F G : ℕ → Index → ℚ}
open Erdos1189.Register

/-! Product weights and ordinary rational differences. Computing a
load uses only its integer coefficients, never a residue alphabet. -/

variable {α : Type}

def mono (c : ℚ) (w : ℕ → α → ℚ) : Machine ℚ α where
  state := Unit
  first _ := c
  turn i a := Matrix.of (fun _ _ => w i a)
  last _ := 1

theorem unit_sum (v : Unit → ℚ) : (∑ i, v i) = v () :=
  sum_eq_single_of_mem () (mem_univ _) (fun _ _ h => (h (Subsingleton.elim _ _)).elim)

theorem mono_read (d : u.Nodup) (c : ℚ) (w : ℕ → α → ℚ) (a : ℕ → α) :
    Register.read (mono c w) a u () = ∏ i ∈ u.toFinset, w i (a i) := by
  induction u with
  | nil => simp [Register.read,mono]
  | cons i u ih =>
    obtain ⟨h,n⟩ := List.nodup_cons.mp d
    rw [Register.read,List.toFinset_cons,prod_insert (by simpa using h),← ih n]
    exact unit_sum (fun j => w i (a i) * Register.read (mono c w) a u j)

theorem mono_score (d : u.Nodup) (c : ℚ) (w : ℕ → α → ℚ) (a : ℕ → α) :
    score (mono c w) u a = c * ∏ i ∈ u.toFinset, w i (a i) := by
  rw [←mono_read d c w a]
  exact unit_sum (fun j => c * Register.read (mono c w) a u j)

def fixed (c : ℚ) : Machine ℚ α := mono c (fun _ _ => 1)

theorem fixed_score (d : u.Nodup) (c : ℚ) (a : ℕ → α) :
    score (fixed c) u a = c := by simp [fixed,mono_score d]

def weight (L i : ℕ) : Device :=
  mono 1 (fun j a => if j = i then ((a.2 * (L/i) : ℕ) : ℚ) else 1)

theorem weight_score (d : u.Nodup) (b : i ∈ u.toFinset) (S : Mask) (e : Index) (L : ℕ) :
    value (weight L i) u S e = (e i * (L/i) : ℕ) := by
  rw [value,weight,mono_score d,prod_eq_single_of_mem i b]
  · simp [letter]
  intro j _ n
  simp [n]

def gap (u : List ℕ) (j : ℕ) : Device :=
  plus (total (weight (period u.toFinset)) u) (minus (fixed (j * period u.toFinset : ℕ)))

theorem gap_score (d : u.Nodup) (t : e.support ⊆ u.toFinset) (S : Mask) (j : ℕ) :
    value (gap u j) u S e = error u.toFinset j e := by
  rw [value,gap,plus_score,total_score _ _ _ d,minus_score,fixed_score d,
    error,sub_eq_add_neg,load,Finsupp.sum,Nat.cast_sum]
  congr 1
  rw [sum_subset t]
  · exact sum_congr rfl fun i b => weight_score d b S e _
  intro i _ n
  simp [Finsupp.notMem_support_iff.mp n]

end
end Erdos1189.Indicator
