import Erdos1189.PivotBound
namespace Erdos1189.Pivot
open Finset
noncomputable section
open scoped Classical
variable {K V α ι : Type} [Field K] [AddCommGroup V] [Module K V]
    {f : α → V} {R : V →ₗ[K] V} {g : V →ₗ[K] K}
    {G : List (V →ₗ[K] K)} {l : List α} {x y : α}

/-! Correctness of the interpolation. There is no need to evaluate
unlisted columns. Indistinguishable inputs get the same reconstruction. -/

variable {v w : V}

theorem split_step (R : V →ₗ[K] V) (q : V) (g : V →ₗ[K] K) (v : V) :
    outer q (row R q g) v + next R q g v = R v := by
  simp only [next,LinearMap.sub_apply,add_sub_cancel]

theorem blind (f : α → V) (l : List α) (e : ∀ h ∈ G, h (R v) = 0) :
    rebuild (steps f G l R) v = 0 := by
  induction l generalizing R with
  | nil => rfl
  | cons x l ih =>
    rw [steps]
    cases y : findRow G (R (f x)) with
    | none => exact ih e
    | some g =>
      have m := e g (present y).1
      have h : next R (R (f x)) g v = R v := by rw [move,m,mul_zero,zero_smul,sub_zero]
      have a : ∀ w ∈ G, w (next R (R (f x)) g v) = 0 := by rwa [h]
      change rebuild ((x,_,_)::_) v = _
      rw [rebuild,LinearMap.add_apply,ih a]
      change ((g (R (f x)))⁻¹ * g (R v)) • R (f x) + 0 = 0
      rw [e g (present y).1,mul_zero,zero_smul,add_zero]

theorem recovers (b : g ∈ G) (t : x ∈ l) (f : α → V) (R : V →ₗ[K] V) :
    g (rebuild (steps f G l R) (f x)) = g (R (f x)) := by
  induction l generalizing R with
  | nil => exact (List.not_mem_nil t).elim
  | cons y l ih =>
    rw [steps]
    cases z : findRow G (R (f y)) with
    | none =>
      rcases List.mem_cons.mp t with rfl|a
      · have a : ∀ h ∈ G, h (R (f x)) = 0 := fun _ h => absent z h
        change g (rebuild (steps f G l R) (f x)) = _
        rw [blind f l a,map_zero,a _ b]
      exact ih a R
    | some h =>
      have a : g (rebuild (steps f G l (next R (R (f y)) h)) (f x)) =
          g (next R (R (f y)) h (f x)) := by
        rcases List.mem_cons.mp t with rfl|w
        · have e := removed_self R (present z).2
          have u : ∀ g ∈ G, g (next R (R (f x)) h (f x)) = 0 := by simp [e]
          rw [blind f l u,e]
        exact ih w _
      change g (rebuild ((y,_,_)::_) (f x)) = _
      rw [rebuild,LinearMap.add_apply,map_add,a,←map_add,split_step]

theorem indistinguishable (f : α → V) (l : List α)
    (e : ∀ g ∈ G, g v = g w) :
    rebuild (solve f G l) v = rebuild (solve f G l) w := by
  rw [←sub_eq_zero,←map_sub]
  exact blind _ _ (by intro h m; simp [e h m])

end
end Erdos1189.Pivot
