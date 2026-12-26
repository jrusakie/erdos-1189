import Erdos1189.RotationCost
namespace Erdos1189.Rotation
open Finset Erdos1189.Register Erdos1189.Grid
open Erdos1189.Orbit
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A : Finset ℕ} {a z g : ℕ → ℕ}
    {F : Machine K ℕ → Machine K ℕ} {M N : Machine K ℕ}
open Erdos1189.Transport Erdos1189.Transport.Direct
open Erdos1189.Indicator

/-! Window algorithm. The actual definition uses only the reduced
pool, field operations, finite lists and comparisons of prices. -/

def pass (K : Type) [Field K] (k x : ℕ) : Machine K ℕ → Machine K ℕ :=
  Pivot.reduce alphabet (sites k x) (fun _ => 0) k

def gate (K : Type) [Field K] (k x : ℕ) :=
  Pivot.compact two (sites k x) (indicator (pass K k x) (sites k x) k)

def solve (K : Type) [Field K] (k x : ℕ) (rate : ℕ → ℚ → ℚ) :=
  (Pivot.assignment (gate K k x) two (sites k x) (bill rate)).map (chosen (sites k x))

theorem works (K : Type) [Field K] (k x : ℕ) :
    faithful (sites k x) k (pass K k x) := by
  obtain ⟨d,v,_⟩ := site_ok k x
  apply fidelity (x:=x) d v
  apply Pivot.implements
  · exact d
  · simp [alphabet]
  · intro i m
    simpa [alphabet] using Nat.succ_le_succ (Pivot.site_ceiling m)
  exact Nat.succ_pos _

theorem recognized (K : Type) [Field K] (t : accepts two (sites k x) a) :
    Register.score (gate K k x) (sites k x) a ≠ 0 ↔
      chosen (sites k x) a ∈ RankGap.boxSet k x := by
  obtain ⟨d,v,_⟩ := site_ok k x
  have s : chosen (sites k x) a ⊆ (sites k x).toFinset := filter_subset _ _
  rw [gate,←Hankel.same (Pivot.correct d _ _) t,←score_ext _ (as_bits t),
    live (works K k x) d v s,RankGap.mem_boxSet]
  have y : ∀ i ∈ chosen (sites k x) a, i ≤ x :=
    fun _ m => Pivot.site_ceiling (List.mem_toFinset.mp (s m))
  exact ⟨fun h => ⟨h.1,h.2,y⟩,fun h => ⟨h.1,h.2.1⟩⟩

theorem choices (K : Type) [Field K] (h : S ∈ RankGap.boxSet k x) :
    ∃ a, accepts two (sites k x) a ∧ Register.score (gate K k x) (sites k x) a ≠ 0 ∧
      chosen (sites k x) a = S := by
  obtain ⟨i,c,b⟩ := RankGap.mem_boxSet.mp h
  have t : accepts two (sites k x) (Indicator.bits S) := fun j _ => bit_two _ j
  have e := chosen_bits ((Profile.kept i c.le b).trans (site_ok k x).2.2)
  exact ⟨_,t,(recognized K t).mpr (e.symm ▸ h),e⟩

variable {rate : ℕ → ℚ → ℚ} {cost : Finset ℕ → ℚ}

theorem negative_iff (K : Type) [Field K] (t : tracks rate cost) (k x : ℕ) :
    solve K k x rate = none ↔ ∀ i ∈ largestModulus k, x < i := by
  rw [solve,Option.map_eq_none_iff,Pivot.empty (site_ok k x).1 (order t)]
  have e : (∀ i ∈ largestModulus k, x < i) ↔ ¬ (RankGap.boxSet k x).Nonempty := by
    constructor
    · rintro l ⟨S,h⟩
      obtain ⟨i,c,b⟩ := RankGap.mem_boxSet.mp h
      exact (l _ ⟨S,i,c,Direct.at_height i.1.nonempty⟩).not_ge (Direct.height_le b)
    rintro h j ⟨S,i,c,b⟩
    by_contra! q
    exact h ⟨S,RankGap.mem_boxSet.mpr ⟨i,c,fun _ m => (b.2 m).trans q⟩⟩
  rw [e]
  constructor
  · rintro l ⟨S,h⟩
    obtain ⟨a,y,z,_⟩ := choices K h
    exact z (l a y)
  intro h a y
  by_contra z
  exact h ⟨_,(recognized K y).mp z⟩

theorem solved (t : tracks rate cost) (e : solve K k x rate = some S) :
    S ∈ RankGap.boxSet k x ∧ ∀ T ∈ RankGap.boxSet k x, cost S ≤ cost T := by
  rw [solve,Option.map_eq_some_iff] at e
  obtain ⟨a,y0,rfl⟩ := e
  obtain ⟨y,z,b⟩ := Pivot.minimizes (site_ok k x).1 (order t) y0
  refine ⟨(recognized K y).mp z,fun T h => ?_⟩
  obtain ⟨w,q,g,rfl⟩ := choices K h
  simpa only [charges t (site_ok k x).1] using b w q g

end
end Erdos1189.Rotation
