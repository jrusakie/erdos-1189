import Erdos1189.KrylovDot
namespace Erdos1189.Krylov
open Finset
variable {V : Type 1} {I : Type} {x y z a b r v : V} {l : List V} {m n : ℕ}
variable [Fintype I] {F : Scheme V} {E : V → I → ℚ} (h : Model F E)

/-! Each nontrivial step spends a new dimension. No spectral
information, pivot search or numerical tolerance is an input. -/

include h

theorem Model.ceiling (s : F.safe l) : l.length ≤ Fintype.card I := by
  let d := fun j : Fin l.length => E (F.act (l.get j))
  have p (i j : Fin l.length) : dotProduct (d i) (d j) =
      F.dot (F.act (l.get i)) (F.act (l.get j)) := (h.reads ..).symm
  have t := List.pairwise_iff_get.mp s.1
  have f : LinearIndependent ℚ d := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro g y i
    have e := congrArg (dotProduct (d i)) y
    rw [dotProduct_sum,dotProduct_zero,sum_eq_single_of_mem i (mem_univ _)] at e
    · rw [dotProduct_smul,p,smul_eq_mul] at e
      exact (mul_eq_zero.mp e).resolve_right (s.2 _ (l.get_mem i))
    intro j _ n
    rw [dotProduct_smul,p]
    rcases lt_or_gt_of_ne n with a|a
    · rw [h.flip,t j i a,smul_zero]
    rw [t i j a,smul_zero]
  simpa only [Fintype.card_fin,Module.finrank_pi] using f.fintype_card_le_finrank

theorem Model.loop (s : F.safe l) (t : F.orthogonal l r) (d : Fintype.card I < n+l.length)
    (w : ∀ i, E b i = E r i + E (F.act v) i) :
    let a := F.go n l r v
    (∀ i, E b i = E a.1 i + E (F.act a.2) i) ∧ (∀ i, E (F.act a.1) i = 0) := by
  induction n generalizing l r v with
  | zero => have := h.ceiling s; omega
  | succ n ih =>
    rw [Scheme.go]
    split
    next y => exact ⟨w,(h.zero_iff _).mp y⟩
    next y =>
      obtain ⟨p,q⟩ := h.advance s t y
      apply ih p q (by rw [List.length_cons]; omega)
      intro i
      rw [w i,h.step,h.image]
      ring

theorem Model.split (d : Fintype.card I ≤ n) (b : V) :
    let a := F.project n b
    (∀ i, E b i = E a.1 i + E (F.act a.2) i) ∧ (∀ i, E (F.act a.1) i = 0) :=
  h.loop (by simp [Scheme.safe]) (by simp [Scheme.orthogonal]) (by simpa using d)
    (fun i => by rw [h.start,add_zero])

end Erdos1189.Krylov
