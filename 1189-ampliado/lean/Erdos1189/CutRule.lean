import Erdos1189.Strike
/-! Correctness of the direct separation rule, including the fresh deletion
quantifier for its optimum regardless of how many blockers it knows. -/
namespace Erdos1189.Transport.Direct
open Finset Grid
variable {A B C D G M R U T : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

theorem cut_sound (v : ∀ i ∈ D, 1 < i) (m : A ∈ cut k P n D) : OpenDemand k P D A := by
  induction n generalizing D with
  | zero => simp [cut] at m
  | succ n ih =>
    rw [cut] at m
    dsimp only at m
    split at m
    next h =>
      split at m
      next e =>
        obtain ⟨d,l,q⟩ := mem_biUnion.mp (best_OK m).1
        obtain ⟨⟨t,c,w⟩,s⟩ := ih (fun i z => v _ (mem_of_mem_erase z)) q
        exact ⟨⟨t.trans (erase_subset _ _),c,w⟩,s⟩
      next e =>
        obtain rfl := mem_singleton.mp m
        exact ⟨(optimum_info v h).1,conflicts_free.mp e⟩
    · simp at m

theorem cut_complete (v : ∀ i ∈ D, 1 < i) (s : D.card < n) (m : OpenDemand k P D B) :
    ∃ A ∈ cut k P n D, Better A B := by
  induction n generalizing D with
  | zero => omega
  | succ n ih =>
    have h := optimum_live v m.1
    rw [cut,dite_eq_left h]
    dsimp only
    split
    next e =>
      obtain ⟨d,l,t⟩ := strike_branch e m.2 m.1.1
      have u := (optimum_info v h).1.1 ((strike_ok e).1 l)
      have small : (D.erase d).card < n := by
        have := card_erase_add_one u
        omega
      obtain ⟨Y,z,b⟩ := ih (fun i u => v _ (mem_of_mem_erase u)) small
        ⟨⟨t,m.1.2⟩,m.2⟩
      have p : Y ∈ (strike P (readOne (optimum k D) h) e).biUnion fun d =>
          cut k P n (D.erase d) := mem_biUnion.mpr ⟨d,l,z⟩
      obtain ⟨X,x,r⟩ := best_exists p
      exact ⟨X,x,r.trans b⟩
    · exact ⟨_,mem_singleton_self _,(optimum_info v h).2 _ m.1⟩

@[irreducible] def survey (k : ℕ) (P : Collection) (D : Mask) := cut k P (D.card+1) D

theorem survey_live (v : ∀ i ∈ D, 1 < i) (m : OpenDemand k P D B) :
    (survey k P D).Nonempty := by
  obtain ⟨A,t,_⟩ := cut_complete v (Nat.lt_succ_self _) m
  unfold survey
  exact ⟨A,t⟩

theorem survey_spec (v : ∀ i ∈ D, 1 < i) (m : A ∈ survey k P D) :
    OpenDemand k P D A ∧ ∀ B, OpenDemand k P D B → Better A B := by
  unfold survey at m
  refine ⟨cut_sound v m,fun B q => ?_⟩
  obtain ⟨C,c,r⟩ := cut_complete v (Nat.lt_succ_self _) q
  exact (card_le_one.mp (cut_small _ _ _ _) C c A m) ▸ r

theorem survey_reassign (v : ∀ i ∈ D, 1 < i) (m : A ∈ survey k P D) :
    IsIrreducibleCoveringSet A := by
  obtain ⟨⟨⟨u,n,w⟩,l⟩,b⟩ := survey_spec v m
  refine ⟨w,fun B z s => ?_⟩
  have t := card_lt_card z
  have y : OpenDemand k P D B :=
    ⟨⟨z.1.trans u,t.le.trans n,s⟩,fun e => l (e.trans (sub_leads z.1))⟩
  exact t.not_ge ((b B y).2 (height_le fun _ h => below_height (z.1 h)))

end Erdos1189.Transport.Direct
