import Erdos1189.DaAdjust

namespace Erdos1189.Dense
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {I : Finset ι} {A B : ι → ℕ} {n U : ℕ}

theorem fill_products (pos : 0 < U)
    (bounds : ∀ i ∈ I, 3*U ≤ A i ∧ 3*U ≤ B i ∧ B i < U^2)
    {r s : ι} (hr : r ∈ I) (hs : s ∈ I) (hne : r ≠ s)
    (lo : 6*U^2 + (∑ i ∈ I, U * B i) ≤ n)
    (hi : n + A r * B r + A s * B s ≤ ∑ i ∈ I, A i * B i) :
    ∃ x y : ι → ℕ, (∀ i ∈ I, U ≤ x i ∧ x i ≤ A i ∧ U ≤ y i ∧ y i ≤ B i) ∧
      (∑ i ∈ I, x i * y i) = n := by
  let S := (I.erase r).erase s
  have he (f : ι → ℕ) : (∑ i ∈ I, f i) = f r + f s + ∑ i ∈ S, f i := by
    have e₁ := Finset.add_sum_erase I f hr
    have e₂ := Finset.add_sum_erase (I.erase r) f (mem_erase.mpr ⟨hne.symm, hs⟩)
    unfold S
    omega
  have sub : S ⊆ I := (erase_subset ..).trans (erase_subset ..)
  let c := 2*U*U + 2*U*(U+1)
  have hc : c ≤ 6*U^2 := by
    have e : U ≤ U^2 := Nat.le_self_pow (by decide) _
    unfold c
    rw [show 2*U*U+2*U*(U+1) = 4*U^2+2*U by ring]
    omega
  have lc : c + (∑ i ∈ S, U * B i) ≤ n :=
    (Nat.add_le_add hc (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _)).trans lo
  rw [he] at hi
  obtain ⟨z,hz,h₁,h₂⟩ := nearly_fill (I:=S) (L:=fun _ => U) (A:=A) (B:=B)
    (n:=n-c) (G:=U^2) (fun i h => by have := (bounds i (sub h)).1; omega)
    (fun i h => (bounds i (sub h)).2.2) (pow_pos pos _) (by omega) (by omega)
  obtain ⟨u,v,lu,hu,lv,hv,e⟩ := two_products pos (n:=n-c-(∑ i ∈ S, z i * B i)) (by omega)
  refine ⟨fun i => if i = r then u else if i = s then v else z i,
          fun i => if i = r then U else if i = s then U+1 else B i, ?_, ?_⟩
  · intro i h
    obtain ⟨a,b,_⟩ := bounds i h
    by_cases h₁ : i = r
    · simp only [h₁,↓reduceIte] at *
      omega
    by_cases h₂ : i = s
    · subst i
      simp only [hne.symm,↓reduceIte]
      omega
    have := hz i (mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,h⟩⟩)
    simp only [h₁,h₂,↓reduceIte]
    omega
  · rw [he]
    simp only [hne.symm,↓reduceIte]
    rw [sum_congr (s₂:=S) rfl (g:=fun j => z j * B j) (fun i h => ?_)]
    · change u*U+v*(U+1) = c + _ at e
      omega
    · obtain ⟨ns,h⟩ := mem_erase.mp h
      have nr := (mem_erase.mp h).1
      simp [ns,nr]

theorem fill_interval (L : ι → ℕ) (hL : ∀ i ∈ I, L i ≤ A i)
    (lo : ∑ i ∈ I, L i ≤ n) (hi : n ≤ ∑ i ∈ I, A i) :
    ∃ x : ι → ℕ, (∀ i ∈ I, L i ≤ x i ∧ x i ≤ A i) ∧ (∑ i ∈ I, x i) = n := by
  obtain ⟨x,hx,a,b⟩ := nearly_fill hL (B:=fun _ => 1) (G:=2)
    (fun _ _ => by decide) (by decide) (n:=n) (by simpa) (by simpa)
  simp only [mul_one] at a b
  by_cases hh : ∑ i ∈ I, x i = n
  · exact ⟨x,hx,hh⟩
  obtain ⟨j,hj,lt⟩ : ∃ j ∈ I, x j < A j := by
    by_contra! h
    have := sum_le_sum h
    omega
  refine ⟨fun i => x i + if i = j then 1 else 0, ?_, ?_⟩
  · intro i hi
    have := hx i hi
    by_cases e : i = j
    · subst i
      simp only [↓reduceIte]
      omega
    simp [e,this]
  · rw [sum_add_distrib]
    simp [hj]
    omega

end
end Erdos1189.Dense
