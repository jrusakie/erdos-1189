import Erdos1189.ProfileAnswer
namespace Erdos1189.Global
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep Erdos1189.Adaptive
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open Transport Transport.Direct
variable {y : ℕ} {w : Index → FieldAt k} {F : Collection}

/-! Increasing the depth preserves every simultaneous certificate.
First zero all entries outside the old box. Every genuinely new row
then has zero total, as all its neighbours miss that box. -/

variable {t₀ : ℕ}

noncomputable section
open scoped Classical

def pad (r : ℕ) (w : Index → R) (b : Index) :=
  if ∀ i, b i ≤ r then w b else 0

theorem original {v : Index → R} (h : r ≤ t₀) (e : Index) :
    amountDue t₀ (pad r v) e = amountDue r v e := by
  rw [amountDue,amountDue,←List.sum_toFinset _ (neighbors_distinct t₀ e),
    ←List.sum_toFinset _ (neighbors_distinct r e)]
  have l : (neighbors r e).toFinset ⊆ (neighbors t₀ e).toFinset := by
    intro b m
    have q := mem_neighbors.mp (List.mem_toFinset.mp m)
    exact List.mem_toFinset.mpr (mem_neighbors.mpr fun i => ⟨(q i).1.trans h,(q i).2⟩)
  rw [←sum_subset l (f:=pad r v)]
  · apply sum_congr rfl
    intro b m
    exact ite_eq_left (fun i => (mem_neighbors.mp (List.mem_toFinset.mp m) i).1)
  intro b g n
  have q := mem_neighbors.mp (List.mem_toFinset.mp g)
  exact ite_eq_right (fun y => n (List.mem_toFinset.mpr
    (mem_neighbors.mpr fun i => ⟨y i,(q i).2⟩)))

theorem lift_vector (h : r ≤ t₀) (v : confirms k r U P w) :
    confirms k t₀ U P (pad r w) := by
  intro e m g
  rw [original h]
  obtain ⟨a,_,s⟩ := entry_iff.mp m
  by_cases q : ∀ i ∈ U, e i ≤ r+1
  · exact v e (entry_iff.mpr ⟨a,q,s⟩) g
  have d : e ≠ 0 := fun p => q (by simp [p])
  have y : neighbors r e = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b n
    have p := mem_neighbors.mp n
    exact q (fun i _ => (p i).2.2.trans (Nat.add_le_add_right (p i).1 _))
  simp [amountDue,y,target,d]

theorem deeper (a : adequate k x r) (g : r ≤ t₀) : adequate k x t₀ := by
  obtain ⟨P,w,t,u⟩ := a
  exact ⟨P,_,t,lift_vector g u⟩

theorem common (a : adequate k x r) (g : reports (Sweep.stock k x) k P) :
    ∃ w, record k x r P w := by
  obtain ⟨Q,w,t⟩ := a
  have y : Q = P := by ext S; rw [certify t,g]
  exact ⟨w,by rwa [←y]⟩

theorem lower_bound (a : adequate k x r) (h : k ≤ x) : Nat.log 2 k / 8 ≤ r := by
  obtain ⟨_,_,p⟩ := a
  exact Barrier.growing p h

end

end Erdos1189.Global
