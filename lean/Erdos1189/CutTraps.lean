import Erdos1189.Resolve
import Erdos1189.Six
/-! Height alone does not force irreducibility. Deleting a fixed
member of a blocking image need not preserve a solution. -/
namespace Erdos1189.Small
open Finset Grid Transport Transport.Direct

def tied : Mask := {2,3,4,6,8,9,24}

theorem need_degree :
    Demand 7 tied tied ∧ (∀ B, Demand 7 tied B → height tied ≤ height B) ∧
      ¬IsIrreducibleCoveringSet tied := by
  have w := (six_iff.mpr (by decide : shift six 12 3 ∈ fourSix)).1.1
  have l : shift six 12 3 ⊂ tied := by decide
  refine ⟨⟨Subset.rfl,by decide, extend_cover w (by decide) l.1⟩,?_,fun h => h.2 _ l w⟩
  rintro B ⟨u,_,c⟩
  obtain ⟨A,s,h⟩ := reduce_to_irreducible c
  have b : ∀ i ∈ A, i ≤ 35 := fun _ q => (by decide : ∀ i ∈ tied, i ≤ 35) _ (u (s q))
  rcases gaps h b with rfl|⟨m,_⟩|⟨m,_⟩
  · exact (False.elim ((by decide : ¬twelve ⊆ tied) (s.trans u)))
  · exact (height_le (by decide : ∀ i ∈ tied, i ≤ 24)).trans (below_height (s m))
  exact False.elim ((by decide : 30 ∉ tied) (u (s m)))

theorem need_branch :
    Positive 6 {twelve} ∧ twelve ⊆ small ∧ 2 ∈ twelve ∧
      (∃ B, OpenDemand 6 {twelve} small B ∧ B.card = 6) ∧
      ¬∃ B, Demand 6 (small.erase 2) B := by
  have p : Positive 6 {twelve} := by
    intro C c
    obtain rfl := mem_singleton.mp c
    exact ⟨first_critical.1,by decide⟩
  have sub : six ⊆ small := by decide
  have c : six.card = 6 := by decide
  refine ⟨p,by decide,by decide,⟨six,⟨⟨sub,c.le,ok6⟩,(p.open_of irr6 c sub).2.2⟩,c⟩,?_⟩
  rintro ⟨B,s,_,w⟩
  exact six_no_two (extend_cover w (by decide) s)

end Erdos1189.Small
