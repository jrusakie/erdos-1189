import Erdos1189.Tiers
/-! Finding the next digit by thinning the alphabets. -/
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R : Finset I} {j : J} {s : ℕ}
variable {d b h c k : ℕ} {a : I → J → ℕ} {i : I} {x : J → ℕ}

variable {F : J → Finset ℕ}

theorem few_light (e : B ⊆ uses S A j) :
    (B.filter (lightPair S A h)).card ≤ h := by
  by_cases v : heavy S A h j
  · have q : B.filter (lightPair S A h) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun i m => ?_
      obtain ⟨l,_,g⟩ := mem_filter.mp m
      exact g j (mem_filter.mp (e l)).2 v
    simp [q]
  · have g : B.filter (lightPair S A h) ⊆ pairs S A j := by
      intro i m
      obtain ⟨x,p,_⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨e x,p⟩
    exact (card_le_card g).trans (not_lt.mp v)

theorem coarse_bound (l : listChoice U D S A a d s b c h F)
    (p : Scales k d s b c h) (g : ∀ i ∈ A, (S i).Nonempty ∧ S i ⊆ U)
    (e : A.card ≤ k) (j : J) :
    ∑ i ∈ uses S (feasibleRows F S A a) j, risk F (S i) ≤ 1/4 := by
  let B := uses S (feasibleRows F S A a) j
  have t : B ⊆ uses S A j := by
    intro i m
    obtain ⟨u,v⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨(mem_filter.mp u).1,v⟩
  have w : (B.card : ℝ) ≤ k := by
    have r : uses S A j ⊆ A := filter_subset _ _
    exact_mod_cast (card_le_card (t.trans r)).trans e
  have z : ((B.filter (lightPair S A h)).card : ℝ) ≤ h := by exact_mod_cast few_light t
  apply (sum_le_sum (s:=B) (fun i m => row_risk l p g (mem_filter.mp m).1)).trans
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have v := mul_le_mul_of_nonneg_right z (rate_nn b 2)
  have f := mul_le_mul_of_nonneg_right w
    (add_nonneg (add_nonneg (rate_nn 2 d) (rate_nn s 3)) (rate_nn c 2))
  obtain ⟨_,_,_,_,n₀,n₁,n₂,n₃⟩ := p
  linarith

theorem mem_feasible : i ∈ feasibleRows F S A a ↔ i ∈ A ∧ ∀ j ∈ S i, a i j ∈ F j :=
  mem_filter

variable [Fintype J]

theorem pick_digit (v : ∀ j, (D j).Nonempty) (p : Scales k d s b c h)
    (e : A.card ≤ k) (g : ∀ i ∈ A, (S i).Nonempty ∧ S i ⊆ U)
    (w : Full D S U A a) :
    ∃ j ∈ U, usable D S A a d s b c h j := by
  by_contra! r
  have q (j : J) : ∃ f : Finset ℕ, f.Nonempty ∧ f ⊆ D j ∧
      (j ∈ U → ∃ t, permitted S A h j t ∧ target s b c t ≤ f.card ∧
          f ⊆ failList D S A a h d j t) := by
    by_cases m : j ∈ U
    · have n := r j m
      unfold usable at n
      push Not at n
      obtain ⟨t,t',y⟩ := n
      have z : 0 < target s b c t := by
        obtain ⟨_,l,u,g,_⟩ := p
        unfold target
        split_ifs <;> omega
      exact ⟨_,card_pos.mp (z.trans_le y),filter_subset _ _,fun _ => ⟨t,t',y,Subset.rfl⟩⟩
    · exact ⟨D j,v j,Subset.rfl,fun x => (m x).elim⟩
  choose F l y c using q
  have o : ∀ i ∈ feasibleRows F S A a, (S i).Nonempty ∧ S i ⊆ U :=
    fun i m => g i (mem_feasible.mp m).1
  obtain ⟨x,b,n⟩ := quiet l (fun j _ => coarse_bound c p g e j) a o
  obtain ⟨i,m,z⟩ := w.2 x (fun j _ => y j (b j))
  have a' : matchingRow S a i x := fun j u => z _ ((g i m).2 u) u
  exact n i (mem_feasible.mpr ⟨m,fun j u => (a' j u) ▸ b j⟩) a'

end
end Erdos1189.Incidence
