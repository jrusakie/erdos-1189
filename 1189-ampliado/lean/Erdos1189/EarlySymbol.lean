import Erdos1189.EarlyPanel
/-! Correctness of the observed eigenvalues at arbitrary degree. -/
namespace Erdos1189.Spectral
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Fibre Erdos1189.Grid
open scoped Classical
variable {K Z : Type} [Field K] {L k m j n s i r d p h : ℕ} {u : List ℕ}
    {U : Finset ℕ} {b c : Index} {ξ : K} {y z : ℕ → ℤ} {E : Index → Index → Prop}

theorem projected_zero (l : 0 < L) (η : IsPrimitiveRoot ξ L)
    (v : ∀ i ∈ u.toFinset, i ∣ L) (d : u.Nodup) (A : Placement L k u.toFinset) :
    space K ↥(range L) (matrix L k r u) ≤ LinearMap.ker (rowRead L ξ A) := by
  refine le_trans (unproject l η d) (Submodule.span_le.mpr ?_)
  rintro x ⟨b,_,_,z,rfl⟩
  let q := writePoint v l η A
  obtain ⟨i,m,e⟩ := q.property.hits z
  exact LinearMap.mem_ker.mpr (orthogonal q.property.size.le _ m e
    (List.mem_toFinset.mp (q.property.inside m)) _)

theorem ratio_action (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    (a : U.card = k) (s : c.support ⊆ U) (t : load L b ≡ load L c [MOD L]) (q : Placement L k U)
    (x : Chain K ↥(range L)) :
    rowRead L ξ q (project L (bump k b x)) =
      symbol L ξ q b c * rowRead L ξ q (project L (bump k c x)) := by
  rw [average h p,average h p,map_smul,map_smul,map_sum,map_sum,
    smul_eq_mul,smul_eq_mul,mul_left_comm (symbol ..)]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  rw [rotate_shift,rotate_shift,map_smul,map_smul,read_shift,read_shift,
    same_power h t,smul_eq_mul,smul_eq_mul,symbol]
  have z := sample_ne a p h q s
  field_simp

theorem admissible (a : u.toFinset.card = k) (l : 0 < L) (η : IsPrimitiveRoot ξ L)
    (v : ∀ i ∈ u.toFinset, i ∣ L) (d : u.Nodup) (f : equalWeight L u.toFinset E)
    {M : Direction E → Panel K L k r u → Panel K L k r u} (m : usable M)
    (A : Placement L k u.toFinset) :
    code E ξ A ∈ strings (projectedRelations K L k r u) (base K L k r u) M := by
  have g := projected_zero (r:=r) l η v d A
  refine ⟨(rowRead L ξ A).comp (fixedWindow K L k (r+1) u).subtype,?_,?_,?_⟩
  · change rowRead L ξ A (cell 0 []) = 1
    simp [rowRead,test_cell,Span.weight]
  · intro x p
    exact g p
  intro t x
  obtain ⟨w,_,b,c⟩ := m t x
  replace b := LinearMap.mem_ker.mp (g b)
  replace c := LinearMap.mem_ker.mp (g c)
  rw [map_sub,sub_eq_zero] at b c
  obtain ⟨_,s,e⟩ := f _ _ t.property
  change rowRead L ξ A (M t x).val = _ * rowRead L ξ A x.val
  rw [b,c,ratio_action l η a s e]
  rfl

end
end Erdos1189.Spectral
