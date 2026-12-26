import Erdos1189.HullResult

namespace Erdos1189.Shell.Hull
open Finset Low
open scoped Classical
noncomputable section

variable {x d m i j y p q N : ℕ} {S : Finset ℕ}


/-! A nonrecursive expression using only the factorization of d. -/

def price (d : ℕ) := max (max 12 d) (d.primeFactors.sup fun p => p^(d.factorization p)*(p+1))

theorem price_iff (a : 1 < d) : price d ≤ x ↔ d ∈ labels x := by
  have n : d ≠ 0 := by omega
  rw [price,max_le_iff,max_le_iff,Finset.sup_le_iff,mem_labels]
  constructor
  · rintro ⟨⟨t,c⟩,s⟩
    refine ⟨a,c,t,fun p hp j u v => ?_⟩
    have r := (hp.pow_dvd_iff_le_factorization n).mp v
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos r)).trans
      (s p (Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self _ u.ne').trans v,n⟩))
  · rintro ⟨_,c,t,s⟩
    refine ⟨⟨t,c⟩,fun p h => ?_⟩
    obtain ⟨hp,l,_⟩ := Nat.mem_primeFactors.mp h
    have m : 0 < d.factorization p :=
      (hp.pow_dvd_iff_le_factorization n).mp (by simpa using l : p^1 ∣ d)
    exact s p hp _ m ((hp.pow_dvd_iff_le_factorization n).mpr le_rfl)

def heightsAt (d : ℕ) : Set ℕ :=
  {x | ∃ S, IsIrreducibleCoveringSet S ∧ d ∈ S ∧ IsGreatest (S : Set ℕ) x}

theorem first_use (a : 1 < d) : IsLeast (heightsAt d) (price d) := by
  have s (n) (g : n ∈ heightsAt d) : price d ≤ n := by
    obtain ⟨S,h,m,t⟩ := g
    exact (price_iff a).mpr (necessary h (fun _ i => t.2 i) m)
  refine ⟨?_,fun _ h => s _ h⟩
  obtain ⟨S,g,m,r⟩ := (exact_labels _ _).mp ((price_iff a).mp (le_refl (price d)))
  have e : S.Nonempty := ⟨d,m⟩
  have u : S.max' e ∈ heightsAt d :=
    ⟨S,g,m,max'_mem _ _,fun i h => le_max' S i h⟩
  exact (le_antisymm (r _ (max'_mem _ _)) (s _ u)) ▸ u

theorem fixed_point (a : 1 < d) : price d = d ↔
    ∃ S, IsIrreducibleCoveringSet S ∧ IsGreatest (S : Set ℕ) d := by
  constructor
  · intro l
    obtain ⟨S,g,t,_⟩ := attainable.mp ((price_iff a).mp l.le)
    exact ⟨S,g,t⟩
  · rintro ⟨S,g,t⟩
    have u := necessary g (fun _ i => t.2 i) t.1
    exact le_antisymm ((price_iff a).mpr u) (le_trans (le_max_right _ _) (le_max_left _ _))

end
end Erdos1189.Shell.Hull
