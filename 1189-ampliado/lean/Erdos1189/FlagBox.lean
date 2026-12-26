import Erdos1189.FlagSave
namespace Erdos1189.Flags
open Finset Matrix Erdos1189.Register Erdos1189.Rotation
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A B : Finset ℕ} {a z : ℕ → ℕ}
    {M : Machine K ℕ}

variable {rate : ℕ → ℚ → ℚ} {cost : Finset ℕ → ℚ}
open Erdos1189.Transport Erdos1189.Indicator

/-! Optimize within a window. Only one program for fixed markings
enters the flag recurrence. -/

def board (K : Type) [Field K] (k x : ℕ) := placement (pass K k x) (sites k x)

def finalists (K : Type) [Field K] (k x : ℕ) (cost : Finset ℕ → ℚ) :=
  (table (board K k x) k cost (sites k x)).filter fun S =>
    S.card = k ∧ finish (board K k x) (flow (board K k x) S (sites k x))

def solveBox (K : Type) [Field K] (k x : ℕ) (cost : Finset ℕ → ℚ) :=
  least cost (finalists K k x cost)

theorem legal_final (h : S ∈ finalists K k x cost) : S ∈ RankGap.boxSet k x := by
  obtain ⟨m,c,t⟩ := mem_filter.mp h
  obtain ⟨s,b⟩ := legal_keys m
  obtain ⟨d,v,_⟩ := site_ok k x
  exact RankGap.mem_boxSet.mpr ⟨(irreducible (works K k x) d v s b).mp t,c,
    fun _ y => Pivot.site_ceiling (List.mem_toFinset.mp (s y))⟩

theorem improved (K : Type) [Field K] (t : tracks rate cost) (m : S ∈ RankGap.boxSet k x) :
    ∃ B ∈ finalists K k x cost, cost B ≤ cost S := by
  obtain ⟨h,c,v⟩ := RankGap.mem_boxSet.mp m
  obtain ⟨d,u,r⟩ := site_ok k x
  have s := (Profile.kept h c.le v).trans r
  have e : finish (board K k x) (flow (board K k x) S (sites k x)) :=
    (irreducible (works K k x) d u s c.le).mpr h
  obtain ⟨B,g,w,l⟩ := represent t d s c.le (active e)
  obtain ⟨n,f⟩ := tag_parts w
  exact ⟨B,mem_filter.mpr ⟨g,n.trans c,by rwa [f]⟩,l⟩

theorem optimal_final (t : tracks rate cost) (e : solveBox K k x cost = some S) :
    S ∈ RankGap.boxSet k x ∧ ∀ T ∈ RankGap.boxSet k x, cost S ≤ cost T := by
  obtain ⟨m,g⟩ := chosen_least e
  refine ⟨legal_final m,fun T q => ?_⟩
  obtain ⟨B,a,b⟩ := improved K t q
  exact (g B a).trans b

theorem negative_box (K : Type) [Field K] (t : tracks rate cost) (k x : ℕ) :
    solveBox K k x cost = none ↔ ∀ i ∈ largestModulus k, x < i := by
  constructor
  · rintro e i ⟨S,h,c,g⟩
    by_contra! p
    have a : S ∈ RankGap.boxSet k x :=
      RankGap.mem_boxSet.mpr ⟨h,c,fun _ m => (g.2 m).trans p⟩
    obtain ⟨B,q,_⟩ := improved K t a
    obtain ⟨_,v⟩ := some_least cost q
    cases v.symm.trans e
  intro h
  cases e : solveBox K k x cost with
  | none => rfl
  | some S =>
    obtain ⟨i,c,b⟩ := RankGap.mem_boxSet.mp (optimal_final t e).1
    exact ((h _ ⟨S,i,c,Direct.at_height i.1.nonempty⟩).not_ge (Direct.height_le b)).elim

end
end Erdos1189.Flags
