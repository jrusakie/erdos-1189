import Erdos1189.TapeMinimum
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}

/-! The exact minimum from functional identities, before factoring
the three tables. -/

variable {R : QuotientTable k} {w q : Quote k}

theorem exact_result (h : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup) :
    result k x A ↔ A ⊆ u.toFinset ∧ A.card = k ∧ ∃ r ≤ k+1, ∃ w q : Quote k, ∃ R,
      equations u r (rule k x A) w q R ∧ visible u r (rule k x A) R A := by
  constructor
  · intro j
    obtain ⟨s,t,b⟩ := necessary h v d j
    exact ⟨s,t,_,le_rfl,b⟩
  rintro ⟨s,t,r,_,w,q,R,a,n⟩
  exact sufficient h v d s t a n

theorem by_support (k x : ℕ) :
    IsLeast (largestModulus k) x ↔ ∃ A, result k x A := by
  constructor
  · intro l
    obtain ⟨A,t,g,n⟩ := l.1
    exact ⟨A,g,n,t,l⟩
  rintro ⟨_,_,_,_,l⟩
  exact l

theorem catalogue (h : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup)
    {B : Mask → Prop} (s : ∀ C, B C → C.card ≤ k) (a : equations u r B w q R) :
    reports (stock k x) k {S ∈ u.toFinset.powerset |
      visible u r B R S ∧ ∀ T, T ⊂ S → ¬visible u r B R T} := by
  intro S
  rw [mem_filter,mem_powerset,recover h v d s a,v]
  tauto

end
end Erdos1189.Tape
