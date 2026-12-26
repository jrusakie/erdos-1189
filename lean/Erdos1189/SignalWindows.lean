import Erdos1189.SignalFull
namespace Erdos1189.Indicator
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}
open Tape

/-! A rectangular alphabet and the forward incidence sum. -/

def boxAt (u : List ℕ) (r : ℕ) := opts (fun _ => range (r+1)) u

def after (u : List ℕ) (b : Index) := opts (fun i => Icc (b i) (b i+1)) u

theorem mem_boxAt (d : u.Nodup) :
    e ∈ boxAt u r ↔ e.support ⊆ u.toFinset ∧ ∀ i, e i ≤ r := by
  simp only [boxAt,opts_iff d,mem_range,Nat.lt_succ_iff]
  refine ⟨fun h => ⟨h.1,fun i => ?_⟩,fun h => ⟨h.1,fun i _ => h.2 i⟩⟩
  by_cases a : i ∈ u
  · exact h.2 _ a
  exact (off h.1 a).le.trans (Nat.zero_le _)

theorem origin (d : u.Nodup) (r : ℕ) : (0 : Index) ∈ boxAt u r := by
  simp [mem_boxAt d]

theorem rectangle (d : u.Nodup) (s : S ⊆ u.toFinset)
    (m : e ∈ ledger S k r) : e ∈ boxAt u (r+1) := by
  obtain ⟨⟨a,_⟩,t,_⟩ := entry_iff.mp m
  refine (mem_boxAt d).mpr ⟨a.trans s,fun i => ?_⟩
  by_cases q : i ∈ e.support
  · exact t i (a q)
  exact (Finsupp.notMem_support_iff.mp q).le.trans (Nat.zero_le _)

theorem mem_after (d : u.Nodup) (m : b ∈ boxAt u r) :
    e ∈ after u b ↔ e ∈ boxAt u (r+1) ∧ shape r e b := by
  obtain ⟨s,a⟩ := (mem_boxAt d).mp m
  rw [after,opts_iff d,mem_boxAt d]
  constructor
  · rintro ⟨f,l⟩
    have q (i) : b i ≤ e i ∧ e i ≤ b i+1 := by
      by_cases h : i ∈ u
      · exact mem_Icc.mp (l i h)
      rw [off f h,off s h]
      omega
    exact ⟨⟨f,fun i => (q i).2.trans (Nat.succ_le_succ (a i))⟩,fun i => ⟨a i,q i⟩⟩
  exact fun h => ⟨h.1.1,fun i _ => mem_Icc.mpr (h.2 i).2⟩

theorem fits (d : u.Nodup) (s : S ⊆ u.toFinset)
    (m : e ∈ ledger S k r) (y : shape r e b) : b ∈ boxAt u r :=
  (mem_boxAt d).mpr ⟨(Finsupp.support_mono
    (show b ≤ e from fun i => (y i).2.1)).trans ((entry_iff.mp m).1.1.trans s),fun i => (y i).1⟩

theorem after_sum (d : u.Nodup) (s : S ⊆ u.toFinset)
    (h : ∀ e ∈ boxAt u (r+1), e ∉ ledger S k r → g e = 0)
    (m : b ∈ boxAt u r) :
    ∑ e ∈ after u b, g e = ∑ e ∈ ledger S k r, g e * vector ℚ r e (b,[]) := by
  have a : after u b = (boxAt u (r+1)).filter fun e => shape r e b := by
    ext e
    rw [mem_after d m,mem_filter]
  rw [a,sum_filter]
  simp only [vector_at,mul_ite,mul_one,mul_zero]
  symm
  exact sum_subset (fun _ t => rectangle d s t) (fun e a z => by simp [h e a z])

end
end Erdos1189.Indicator
