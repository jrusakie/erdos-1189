import Erdos1189.TapeOptions
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}

/-! Coordinatewise predecessor alphabets. Neither these alphabets nor
the shift operator need to list the admissible supports. -/

def power (r : ℕ) (_ : ℕ) := range (r+2)
def token (i : ℕ) := range (i+1)
def digit (i : ℕ) := range i

def stepBack (r n : ℕ) := (Icc (n-1) n).filter (· ≤ r)

theorem power_iff (d : u.Nodup) :
    e ∈ opts (power r) u ↔ e.support ⊆ u.toFinset ∧ ∀ i ∈ u, e i ≤ r+1 := by
  simp only [opts_iff d,power,mem_range,Nat.lt_succ_iff]

theorem back_iff (d : u.Nodup) (s : e.support ⊆ u.toFinset) :
    b ∈ opts (fun i => stepBack r (e i)) u ↔ b ∈ neighbors r e := by
  simp only [opts_iff d,stepBack,mem_filter,mem_Icc,mem_neighbors,shape]
  constructor
  · rintro ⟨h,q⟩ i
    by_cases v : i ∈ u
    · have := q i v
      omega
    rw [off h v,off s v]
    omega
  intro g
  constructor
  · intro i m
    exact s (Finsupp.mem_support_iff.mpr (fun z => Finsupp.mem_support_iff.mp m
      (Nat.eq_zero_of_le_zero ((g i).2.1.trans z.le))))
  intro i _
  have := g i
  omega

theorem at_zero (u : List ℕ) (d : u.Nodup) (v : ∀ i ∈ u, 1 < i) :
    0 ∈ opts digit u := by
  rw [opts_iff d]
  exact ⟨by simp,fun i m => mem_range.mpr (Nat.zero_lt_of_lt (v i m))⟩

theorem tokens (d : u.Nodup) :
    c ∈ opts token u ↔ c.support ⊆ u.toFinset ∧ ∀ i ∈ u, c i ≤ i := by
  simp only [opts_iff d,token,mem_range,Nat.lt_succ_iff]

theorem due (d : u.Nodup) (s : e.support ⊆ u.toFinset) (r : ℕ) (w : Index → K) :
    ∑ b ∈ opts (fun i => stepBack r (e i)) u, w b = amountDue r w e := by
  have v : opts (fun i => stepBack r (e i)) u = (neighbors r e).toFinset := by
    ext b
    rw [back_iff d s,List.mem_toFinset]
  rw [v,amountDue,List.sum_toFinset _ (neighbors_distinct r e)]

end
end Erdos1189.Tape
