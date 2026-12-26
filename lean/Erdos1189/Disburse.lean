import Erdos1189.Allocate
namespace Erdos1189.Compression
open Erdos1189.Phase Finset Matrix Erdos1189.Register Erdos1189.Span Erdos1189.Tape Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {α β γ : Type} {S₀ : Type} [Fintype S₀]
variable {e c b z : Index} {P : Collection} {w : Quote k} {A S T C : Mask}

/-! Add the pieces of the decorated quotient, preserving their
individual identities. -/

variable {B : Mask → Prop}

theorem combined (v : u.toFinset = stock k x) (d : u.Nodup) (l : u ≠ [])
    (p : policy u.toFinset k B) (g : record k x r P w) :
    ∃ R : Decorated k, width R ≤ budget k r u.length * (2 * period u.toFinset) ∧
      constantAlong u r B (quotient u R) ∧
      ∀ e ∈ opts (power r) u, Tape.response u B (quotient u R) e = net k r u w e := by
  choose M h t using account v d l p g
  obtain ⟨R,b,y⟩ := assemble (u:=u) (masks k u) M _ (fun S _ => h S)
  have f (e c z : Index) : Tape.contribution u B (quotient u R) e c z =
      ∑ S ∈ masks k u, Tape.contribution u B (quotient u (M S)) e c z := by
    simp only [Tape.contribution,quotient,y,mul_sum]
    split <;> simp
  refine ⟨R,?_,?_,?_⟩
  · rw [budget,mul_assoc]
    exact b.trans (Nat.mul_le_mul_right _ (fits u k))
  · intro e m c a z n
    rw [f,f]
    exact sum_congr rfl fun S _ => (t S).1 e m c a z n
  intro e m
  have a : Tape.response u B (quotient u R) e =
      ∑ S ∈ masks k u, Tape.response u B (quotient u (M S)) e := by
    simp only [Tape.response,f]
    rw [sum_comm]
  rw [a]
  by_cases j : e.support ∈ masks k u
  · rw [sum_eq_single_of_mem _ j,(t _).2 e m,ite_eq_left rfl]
    intro S _ ne
    rw [(t _).2 e m,ite_eq_right (Ne.symm ne)]
  have l : e ∉ ledger u.toFinset k r := fun o => j
    (mem_filter.mpr ⟨mem_powerset.mpr (entry_iff.mp o).1.1,(entry_iff.mp o).1.2⟩)
  have z : net k r u w e = 0 := ite_eq_right l
  rw [z]
  exact sum_eq_zero fun S _ => by rw [(t _).2 e m,z,ite_self]

end
end Erdos1189.Compression
