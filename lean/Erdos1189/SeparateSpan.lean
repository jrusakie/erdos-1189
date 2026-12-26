import Erdos1189.ColumnSpan
/-! A placement separates the constant vector from every lifted column. -/
namespace Erdos1189.Span
noncomputable section
open Finset
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}

def weight (S : Finset ℕ) (t : ℕ → K) (b : Index) :=
  if b.support ⊆ S then ∏ i ∈ S, t i ^ (b i) else 0

def test (S : Finset ℕ) (t : ℕ → K) : Chain K Z →ₗ[K] K :=
  Finsupp.linearCombination K (fun q => weight S t q.1)

theorem weight_add (S : Finset ℕ) (t : ℕ → K) (b c : Index) :
    weight S t (b+c) = weight S t b * weight S t c := by
  by_cases h : b.support ⊆ S
  · by_cases g : c.support ⊆ S
    · simp [weight,plus_support,union_subset_iff,h,g,pow_add,prod_mul_distrib]
    · simp [weight,plus_support,union_subset_iff,g]
  · simp [weight,plus_support,union_subset_iff,h]

theorem weight_step (m : i ∈ S) (t : ℕ → K) : weight S t (step i 1) = t i := by
  rw [weight,ite_eq_left (by rw [step_support Nat.one_pos]; exact singleton_subset_iff.mpr m),
    prod_eq_single_of_mem i m,step_at,pow_one]
  intro j _ n
  rw [step_off n.symm,pow_zero]

theorem test_cell (S : Finset ℕ) (t : ℕ → K) :
    test S t (cell b l) = weight S t b := by simp [cell,test]

theorem test_bump (p : S.card ≤ k) (t : ℕ → K) (x : Chain K Z) (c : Index) :
    test S t (bump k c x) = weight S t c * test S t x := by
  induction x using build with
  | h0 => simp
  | add x y f g => simp only [map_add,f,g,mul_add]
  | mul u b l =>
    rw [map_smul,map_smul,map_smul,bump_cell,test_cell,smul_eq_mul,smul_eq_mul,
        mul_left_comm,mul_comm (weight S t c),←weight_add]
    split
    · rw [test_cell]
    next e =>
      have q : ¬ (b+c).support ⊆ S := fun h => e ((card_le_card h).trans p)
      rw [map_zero,weight,ite_eq_right q]

theorem orthogonal (p : S.card ≤ k) (t : ℕ → K) (h : i ∈ S) (v : t i = a z i)
    (m : i ∈ u) (x : Chain K Z) :
    test S t (product a k z u x) = 0 := by
  rw [product_perm (List.perm_cons_erase m),product_cons,factor_apply,map_sub,
    test_bump p,weight_step h,v,map_smul,smul_eq_mul,sub_self]

theorem Hittable.separate (h : Hittable a k u.toFinset) (r : ℕ) :
    ¬certificate a k u r := by
  obtain ⟨S,u1,p,t,g⟩ := h
  have v : Submodule.span K (columns a k u r) ≤ LinearMap.ker (test S t) := by
    apply Submodule.span_le.mpr
    rintro y ⟨b,_,_,z,rfl⟩
    obtain ⟨d,m,e⟩ := g z
    exact LinearMap.mem_ker.mpr (orthogonal p t m e (List.mem_toFinset.mp (u1 m)) _)
  intro w
  have l := LinearMap.mem_ker.mp (v w)
  rw [test_cell] at l
  simp [weight] at l

theorem certificate_iff [Fintype Z] (p : ∀ z i, a z i ≠ 0) (f : u.Nodup) :
    certificate a k u k ↔ ¬ Hittable a k u.toFinset :=
  ⟨fun h g => g.separate _ h,full_span p f⟩

theorem early_iff [Fintype Z] (p : ∀ z i, a z i ≠ 0) (f : u.Nodup) :
    (∃ r ≤ k, certificate a k u r) ↔ ¬ Hittable a k u.toFinset := by
  refine ⟨?_,fun n => ⟨k,le_rfl,full_span p f n⟩⟩
  rintro ⟨r,_,t⟩ g
  exact g.separate _ t

end
end Erdos1189.Span
