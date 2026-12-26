import Erdos1189.PivotRecover
import Erdos1189.SelectiveSort
namespace Erdos1189.Pivot
open Finset
noncomputable section
open scoped Classical
variable {K V α ι : Type} [Field K] [AddCommGroup V] [Module K V]
    {f : α → V} {R : V →ₗ[K] V} {g : V →ₗ[K] K}
    {G : List (V →ₗ[K] K)} {l : List α} {x y : α}

/-! Priority is imposed before pivoting. Testing a column against
the residual requires only the coordinate projections. -/

variable [Fintype ι] {c : α → ℚ}

def labels (B : List (Part K V α)) := B.map Prod.fst

theorem retained (m : x ∈ labels (steps f G l R)) : x ∈ l := by
  induction l generalizing R with
  | nil => exact (List.not_mem_nil m).elim
  | cons y l ih =>
    rw [steps] at m
    cases t : findRow G (R (f y)) with
    | none =>
      simp only [t] at m
      exact List.mem_cons_of_mem _ (ih m)
    | some h =>
      simp only [t,labels,List.map_cons,List.mem_cons] at m
      exact List.mem_cons.mpr (m.imp_right fun h => ih h)

theorem better {f : α → ι → K} {g : (ι → K) →ₗ[K] K} {R : (ι → K) →ₗ[K] (ι → K)}
    (p : l.Pairwise (fun i j => c i ≤ c j)) (b : x ∈ l) (w : g (f x) ≠ 0)
    (a : ∀ v, g (R v) = g v) :
    ∃ y ∈ labels (steps f (probes K ι) l R), c y ≤ c x ∧ g (f y) ≠ 0 := by
  induction l generalizing R with
  | nil => exact (List.not_mem_nil b).elim
  | cons y l ih =>
    obtain ⟨z,p⟩ := List.pairwise_cons.mp p
    rw [steps]
    cases t : findRow (probes K ι) (R (f y)) with
    | none =>
      have u : R (f y) = 0 := by ext i; exact absent t (basic i)
      rcases List.mem_cons.mp b with rfl|e
      · exact (w (by rw [←a,u,map_zero])).elim
      exact ih p e a
    | some h =>
      by_cases m : g (f y) = 0
      · have d : x ∈ l := (List.mem_cons.mp b).resolve_left (by rintro rfl; exact w m)
        have q (v : ι → K) : g (next R (R (f y)) h v) = g v := by
          rw [move,map_sub,map_smul,a,a,m,smul_zero,sub_zero]
        obtain ⟨u,i,t,j⟩ := ih p d q
        exact ⟨u,List.mem_cons_of_mem _ i,t,j⟩
      refine ⟨y,List.mem_cons_self,?_,m⟩
      rcases List.mem_cons.mp b with rfl|e
      · exact le_rfl
      exact z _ e

def choose (f : α → ι → K) (c : α → ℚ) (l : List α) :=
  labels (solve f (probes K ι) (Selective.order c l))

theorem chosen {f : α → ι → K} (m : x ∈ choose f c l) : x ∈ l :=
  List.mem_mergeSort.mp (retained m)

theorem bounded (f : α → ι → K) (c : α → ℚ) (l : List α) :
    (choose f c l).length ≤ Fintype.card ι := by
  rw [choose,labels,List.length_map]
  exact limit _ _

theorem substitute {f : α → ι → K} (c : α → ℚ) (g : (ι → K) →ₗ[K] K)
    (b : x ∈ l) (t : g (f x) ≠ 0) : ∃ y ∈ choose f c l, c y ≤ c x ∧ g (f y) ≠ 0 :=
  better (Selective.sorted _ _) (List.mem_mergeSort.mpr b) t (fun _ => rfl)

end
end Erdos1189.Pivot
