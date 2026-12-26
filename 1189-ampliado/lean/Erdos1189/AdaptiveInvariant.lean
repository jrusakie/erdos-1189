import Erdos1189.AdaptivePivot
namespace Erdos1189.Adaptive
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

/-! It suffices to add violated rows. At full depth, dependence of
any of them proves the support wins. -/

variable [DecidableEq R] {w : Index → R} {F : List (Raw R × R)}
    {φ : R →+* K}

def trained (φ : R →+* K) (r : ℕ) (w : Index → R) (H : Finset Index)
    (F : List (Raw R × R)) :=
  (∀ l : Reader K, (∀ a ∈ H, l (line K r a) = 0) →
      ∀ x, l (action φ (bare F) x) = l x) ∧
  (∀ a ∈ H, action φ (bare F) (line K r a) = 0) ∧
  (∀ a ∈ H, response φ F (line K r a) = φ (shortfall r w a)) ∧ F.length = H.card

theorem initial (φ : R →+* K) (r : ℕ) (w : Index → R) : trained φ r w ∅ [] := by
  simp [trained,bare,action]

theorem train (j : trained φ r w H F)
    (s : locate (reduce r F e) ≠ none) (t : e ∉ H) :
    trained φ r w (insert e H) (pivot r w F e) := by
  obtain ⟨f,g,a,b⟩ := j
  refine ⟨fun l y x => ?_,fun i h => ?_,fun i h => ?_,?_⟩
  · have u := f l (fun i m => y i (mem_insert_of_mem m))
    have n : l (readOver φ Unit (reduce r F e)) = 0 := by
      rw [reduced,u,y _ (mem_insert_self ..)]
    rw [extension,action_next,LinearMap.comp_apply,ignored l n,u]
  · rcases mem_insert.mp h with rfl|m
    · exact now_fixed ..
    rw [extension,action_next,LinearMap.comp_apply,g _ m,map_zero]
  · rcases mem_insert.mp h with rfl|m
    · exact accurate φ w s
    rw [pivot,response_more,g _ m,map_zero,add_zero,a _ m]
  simp [pivot,b,t]

theorem new_failure (j : trained φ r w H F)
    (p : amountDue r (amend w e.support (weights F)) e ≠ target R e) : e ∉ H :=
  fun i => p ((settled φ).mpr (j.2.2.1 e i))

theorem win (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (j : trained φ (k+1) w H F) (a : H ⊆ ledger U k (k+1))
    (h : e ∈ ledger U k (k+1)) (t : e ∉ H)
    (s : locate (reduce (k+1) F e) = none) : IsCoveringSet e.support := by
  by_contra q
  obtain ⟨l,p,g⟩ := independent η v h q
  have y := j.1 l (fun i m => g i (a m) (fun d => t (d ▸ m))) (line K (k+1) e)
  rw [(killed φ).mp s,map_zero,p] at y
  exact zero_ne_one y

end Erdos1189.Adaptive
