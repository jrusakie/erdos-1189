import Erdos1189.ReadCorners
import Mathlib.LinearAlgebra.Dual.Lemmas
/-! Take the dual over the rationals, with value 1 at the origin. -/
namespace Erdos1189.Pattern
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {u v : List ℕ} {S T U D : Finset ℕ}
    {L k m i j n r d : ℕ} {b c : Index} {a g : ℕ → ℕ} {f p : Index → ℚ}

open Erdos1189.Phase

theorem separate (P : Submodule ℚ (Chain ℚ Unit)) :
    cell 0 [] ∉ P ↔ ∃ l : Form, listen l 0 = 1 ∧ P ≤ LinearMap.ker l := by
  constructor
  · intro h
    have e : P.mkQ (cell 0 []) ≠ 0 := by
      rwa [Ne,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    obtain ⟨l,r⟩ := Module.Projective.exists_dual_eq_one ℚ e
    refine ⟨l.comp P.mkQ,r,fun x s => LinearMap.mem_ker.mpr ?_⟩
    rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero P).mpr s,map_zero]
  · rintro ⟨l,q,t⟩ h
    exact zero_ne_one ((LinearMap.mem_ker.mp (t h)).symm.trans q)

def read (f : Index → ℚ) : Form := Finsupp.linearCombination ℚ (fun b => f b.1)

theorem read_all (f : Index → ℚ) : listen (read f) = f := by
  funext b
  simp [listen,read,cell]

theorem dual_iff (d : u.Nodup) :
    Phase.rejects L k r u = false ↔
      ∃ f : Index → ℚ, f 0 = 1 ∧ Long (trim L k f) u r := by
  rw [←Bool.not_eq_true,Phase.rejects,accepts_iff ℚ Unit,parse,parse,add_zero,Rat.cast_one,one_smul,
    separate]
  constructor
  · rintro ⟨l,e,h⟩
    exact ⟨listen l,e,(flat_iff d).mp ((vanished l d).mpr h)⟩
  · rintro ⟨f,e,h⟩
    refine ⟨read f,by rwa [read_all],(vanished _ d).mp ?_⟩
    rw [read_all]
    exact (flat_iff d).mpr h
end
end Erdos1189.Pattern
