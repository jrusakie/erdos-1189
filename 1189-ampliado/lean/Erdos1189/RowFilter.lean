import Erdos1189.ActiveRows
/-! Restrict a column by a predicate on the support of the row. -/
namespace Erdos1189.Row
open Finset Erdos1189.Span Erdos1189.Phase
variable {K : Type} [Field K] {Z : Type} {L k m i j n r d : ℕ} {u v : List ℕ} {S T U D : Finset ℕ}
    {b c e : Index} {ξ : K}

variable {P Q : Finset ℕ → Prop} [DecidablePred P] [DecidablePred Q] {C : Col} {F : List Col}

def keep (P : Finset ℕ → Prop) [DecidablePred P] (C : Col) : Col :=
  C.filter fun t => decide (P t.1.support)

noncomputable def projectTo (P : Finset ℕ → Prop) [DecidablePred P] : Chain K Z →ₗ[K] Chain K Z :=
  Erdos1189.Span.extend fun b l => if P b.support then cell b l else 0

theorem onto_cell (P : Finset ℕ → Prop) [DecidablePred P] (l : List Z) :
    projectTo (K:=K) P (cell b l) = if P b.support then cell b l else 0 :=
  extend_cell _

theorem through (P : Finset ℕ → Prop) [DecidablePred P] (Z : Type) (C : Col) :
    parse K Z (keep P C) = projectTo P (parse K Z C) := by
  induction C with
  | nil => simp [keep,parse]
  | cons p C ih =>
    rcases p with ⟨b,t⟩
    rw [parse,map_add,map_smul,onto_cell,←ih]
    by_cases q : P b.support <;> simp [keep,parse,q]

theorem inside (p : ∀ a ∈ C, P (Prod.fst a).support) : keep P C = C := by
  apply List.filter_eq_self.mpr
  exact fun a m => decide_eq_true (p a m)

theorem outside (p : ∀ a ∈ C, ¬P (Prod.fst a).support) : keep P C = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a t
  obtain ⟨m,e⟩ := List.mem_filter.mp t
  exact p a m (of_decide_eq_true e)

def outsideSpan (K : Type) [Field K] (L : ℕ) (e : Index) (F : List Col) : Prop :=
  cell e [] ∉ space K ↥(range L) F

theorem reject_iff (K : Type) [Field K] [CharZero K] (e : Index) (F : List Col) (L : ℕ) :
    accepts F [(e,1)] = false ↔ outsideSpan K L e F := by
  rw [←Bool.not_eq_true,accepts_iff K ↥(range L),parse,parse,add_zero,Rat.cast_one,one_smul]
  rfl

theorem separator (K : Type) [Field K] (e : Index) (F : List Col) (L : ℕ) :
    outsideSpan K L e F ↔
      ∃ l : Form K L, l (cell e []) ≠ 0 ∧ ∀ C ∈ F, l (parse K _ C) = 0 := by
  unfold outsideSpan
  let M := space K ↥(range L) F
  constructor
  · intro h
    have d : M.mkQ (cell e []) ≠ 0 := by
      rwa [Ne,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    obtain ⟨l,r⟩ := Module.Projective.exists_dual_eq_one K d
    refine ⟨l.comp M.mkQ,by rw [LinearMap.comp_apply,r]; exact one_ne_zero,fun C m => ?_⟩
    rw [LinearMap.comp_apply,Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero M).mpr (space_mem K _ m),map_zero]
  · rintro ⟨l,q,t⟩ h
    have v : M ≤ LinearMap.ker l := by
      apply Submodule.span_le.mpr
      rintro x ⟨C,m,rfl⟩
      exact LinearMap.mem_ker.mpr (t C m)
    exact q (LinearMap.mem_ker.mp (v h))
end Erdos1189.Row
