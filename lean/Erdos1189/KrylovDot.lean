import Erdos1189.KrylovScheme
namespace Erdos1189.Krylov
open Finset
variable {V : Type 1} {I : Type} {x y z a b r v : V} {l : List V} {m n : ℕ}
variable [Fintype I] {F : Scheme V} {E : V → I → ℚ} (h : Model F E)

include h

theorem Model.flip (x y : V) : F.dot x y = F.dot y x := by
  rw [h.reads,h.reads]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem Model.zero_iff (x : V) : F.dot x x = 0 ↔ ∀ i, E x i = 0 := by
  simp [h.reads,sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ (univ : Finset I)) =>
    mul_self_nonneg (E x i))]

theorem Model.left (x : V) (t : ℚ) (y z : V) :
    F.dot (F.mix x t y) z = F.dot x z + t * F.dot y z := by
  simp only [h.reads,h.step,add_mul,mul_assoc,sum_add_distrib,mul_sum]

theorem Model.acted (x : V) (t : ℚ) (y z : V) :
    F.dot (F.act (F.mix x t y)) z = F.dot (F.act x) z + t * F.dot (F.act y) z := by
  rw [←h.symmetric,h.left,h.symmetric,h.symmetric]

theorem Model.remove (x z : V) (n : F.dot (F.act z) (F.act z) ≠ 0) :
    F.dot (F.act (F.dropAlong x z)) (F.act z) = 0 := by
  rw [Scheme.dropAlong,h.acted,neg_mul,div_mul_cancel₀ _ n,add_neg_cancel]

theorem Model.keep (x y z : V) (t : F.dot y (F.act z) = 0) :
    F.dot y (F.act (F.dropAlong x z)) = F.dot y (F.act x) := by
  rw [h.flip,Scheme.dropAlong,h.acted,h.flip (F.act z) y,t,mul_zero,add_zero,h.flip]

theorem Model.rest (l : List V) (x y : V) (t : F.orthogonal l y) :
    F.dot y (F.act (F.reduce l x)) = F.dot y (F.act x) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [Scheme.reduce,h.keep _ _ _ (t z List.mem_cons_self)]
    exact ih fun i m => t i (List.mem_cons_of_mem _ m)

theorem Model.clear (s : F.safe l) (x : V) :
    F.orthogonal l (F.act (F.reduce l x)) := by
  induction l with
  | nil => exact fun _ t => (List.not_mem_nil t).elim
  | cons z l ih =>
    obtain ⟨p,q⟩ := List.pairwise_cons.mp s.1
    have w := ih ⟨q,fun i m => s.2 i (List.mem_cons_of_mem _ m)⟩
    intro i m
    rw [Scheme.reduce]
    rcases List.mem_cons.mp m with rfl|m
    · exact h.remove _ _ (s.2 _ List.mem_cons_self)
    rw [Scheme.dropAlong,h.acted,p i m,w i m,mul_zero,add_zero]

theorem Model.advance (s : F.safe l) (t : F.orthogonal l x)
    (n : F.dot (F.act x) (F.act x) ≠ 0) :
    let z := F.reduce l (F.act x)
    F.safe (z::l) ∧ F.orthogonal (z::l) (F.mix x (-(F.ratio x z)) (F.act z)) := by
  let z := F.reduce l (F.act x)
  have f := h.clear s (F.act x)
  have g : F.dot (F.act z) (F.act z) ≠ 0 := by
    intro m
    have e := (h.rest l (F.act x) x t).trans (h.symmetric _ _)
    apply n
    rw [←e,h.reads]
    exact sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((h.zero_iff _).mp m i)
  refine ⟨⟨List.pairwise_cons.mpr ⟨f,s.1⟩,?_⟩,?_⟩
  · intro y m
    rcases List.mem_cons.mp m with rfl|m
    · exact g
    exact s.2 _ m
  intro i m
  rw [h.left]
  rcases List.mem_cons.mp m with m|m
  · rw [m,Scheme.ratio,neg_mul,div_mul_cancel₀ _ g,add_neg_cancel]
  rw [f i m,t i m,mul_zero,add_zero]

end Erdos1189.Krylov
