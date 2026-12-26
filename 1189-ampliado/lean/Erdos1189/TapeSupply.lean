import Erdos1189.TapeCertificate
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}

/-! Constructing the quotient as one term per nonzero discrepancy
on a balanced support. -/

variable {B : Mask → Prop} {R : QuotientTable k} {w q : Quote k}

def policy (U : Mask) (k : ℕ) (B : Mask → Prop) :=
  ∀ C ⊆ U, C.card ≤ k → IsIrreducibleCoveringSet C → B C

def gap (r : ℕ) (w : Quote k) (e : Index) := target (FieldAt k) e - amountDue r w e

theorem certificate_needed (v : u.toFinset = stock k x) (d : u.Nodup)
    (b : policy u.toFinset k B)
    (g : record k x r P w) (t : e ∈ ledger u.toFinset k r) (y : gap r w e ≠ 0) :
    ∃ c ∈ opts token u, (c.support ⊆ e.support ∧ B c.support) ∧ ∀ z, hits k u c z ≠ 0 := by
  have f : ∃ S ∈ P, S ⊆ e.support := by
    by_contra! h
    have q := g.2 e (v ▸ t) h
    exact y (sub_eq_zero.mpr q.symm)
  obtain ⟨S,m,l⟩ := f
  obtain ⟨a,u',j⟩ := (certify g S).mp m
  rw [←v] at a
  obtain ⟨c,s,h,p⟩ := markable d a u' j.1
  exact ⟨c,s,by rw [h]; exact ⟨l,b S a u' j⟩,p⟩

theorem supply (v : u.toFinset = stock k x) (d : u.Nodup)
    (b : policy u.toFinset k B) (g : record k x r P w) (e : Index) :
    ∃ f : Index → Index → FieldAt k,
      (∀ c ∈ opts token u, ∀ z ∈ opts digit u,
        contribution u B (fun _ => f) e c z = contribution u B (fun _ => f) e c 0) ∧
      response u B (fun _ => f) e =
        if e ∈ ledger u.toFinset k r then gap r w e else 0 := by
  by_cases a : e ∈ ledger u.toFinset k r ∧ gap r w e ≠ 0
  · obtain ⟨c,m,h,q⟩ := certificate_needed v d b g a.1 a.2
    let f (c' z : Index) := if c = c' then gap r w e / hits k u c z else 0
    have t (z : Index) : contribution u B (fun _ => f) e c z = gap r w e := by
      rw [contribution,ite_eq_left h]
      simp [f,mul_div_cancel₀ _ (q z)]
    refine ⟨f,?_,?_⟩
    · intro c' _ z _
      by_cases y : c = c'
      · subst c'
        rw [t,t]
      simp [contribution,f,y]
    rw [response,sum_eq_single_of_mem c m,t,ite_eq_left a.1]
    intro c' _ y
    simp [contribution,f,Ne.symm y]
  refine ⟨fun _ _ => 0,by simp [contribution],?_⟩
  by_cases c : e ∈ ledger u.toFinset k r
  · have f : gap r w e = 0 := Classical.byContradiction fun z => a ⟨c,z⟩
    simp [response,contribution,f]
  simp [response,contribution,c]

theorem complete (h : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup)
    (b : policy u.toFinset k B) (g : record k x r P w) :
    ∃ q R, equations u r B w q R := by
  choose R t y using supply v d b g
  refine ⟨fun e => gap r w e / fault k u.toFinset e,R,fun e _ => t e,?_⟩
  intro e m
  have l : response u B R e = if e ∈ ledger u.toFinset k r then gap r w e else 0 := y e
  simp only [l,ledger_iff h v d,m,true_and]
  by_cases z : fault k u.toFinset e = 0
  · rw [ite_eq_left z,z,zero_mul,add_zero,gap,add_sub_cancel]
  rw [ite_eq_right z,add_zero,mul_div_cancel₀ _ z,gap,add_sub_cancel]

end
end Erdos1189.Tape
