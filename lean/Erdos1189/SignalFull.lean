import Erdos1189.SignalDual
namespace Erdos1189.Indicator
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}

/-! The two signals are linear in their coefficients and can be
linked by a single scalar. That value is automatically a bit. -/

theorem positive (t : S.card ≤ k) (p : IsCoveringSet S) (r : ℕ) :
    ∃ g, relation S k r g ∧ g 0 = 1 := by
  let L := period S
  let u := S.sort (· ≤ ·)
  have f : u.Nodup := sort_nodup _ _
  have j : u.toFinset = S := sort_toFinset _ _
  have η := Complex.isPrimitiveRoot_exp _ (period_ne p.1)
  obtain ⟨l,b,h⟩ := placement_rows η p.1 j.subset f j.symm.subset p t r
  have a : outsideSpan ℂ L 0 (Row.table S k r) := by
    refine (separator _ _ _ _).mpr ⟨l,(h _).mpr (by simp),?_⟩
    intro C q
    obtain ⟨w,z,rfl⟩ := List.mem_map.mp q
    exact b _ z
  have c := (reject_iff ℂ _ _ L).mpr a
  obtain ⟨g,n,z⟩ := (separator ℚ _ _ L).mp ((reject_iff ℚ _ _ L).mp c)
  have y : ZeroOn L k r u g := fun w m => z _ (List.mem_map.mpr ⟨w,m,rfl⟩)
  have v := winning_relation ℚ f j g y
  let x := g (cell 0 [])
  refine ⟨fun i => x⁻¹ * g (cell i []),?_,inv_mul_cancel₀ n⟩
  rw [relation]
  simp only [mul_smul,←Finset.smul_sum,v,smul_zero]

def linked (S : Mask) (k r : ℕ) (g w : Index → ℚ) :=
  relation S k k g ∧ paid S k r w (1-g 0)

def bit (S : Mask) : ℚ := if IsCoveringSet S then 1 else 0

theorem correct (v : ∀ i ∈ S, 1 < i) (t : S.card ≤ k) (h : linked S k r g w) :
    g 0 = bit S := by
  unfold bit
  split
  next y =>
    obtain ⟨f,c,b⟩ := positive t y r
    have d := orthogonal c h.2
    rw [b,one_mul,sub_eq_zero] at d
    exact d.symm
  next y =>
    obtain ⟨f,c⟩ := negative v y (le_refl k)
    simpa using orthogonal h.1 c

theorem available (v : ∀ i ∈ S, 1 < i) (t : S.card ≤ k) (h : k ≤ r) :
    ∃ g w, linked S k r g w := by
  by_cases a : IsCoveringSet S
  · obtain ⟨g,y,z⟩ := positive t a k
    exact ⟨g,(fun _ => 0),y,fun e _ => by simp [z,amountDue]⟩
  obtain ⟨w,f⟩ := negative v a h
  exact ⟨(fun _ => 0),w,by simp [relation],by simpa using f⟩

end
end Erdos1189.Indicator
