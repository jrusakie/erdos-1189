import Erdos1189.HullTop

namespace Erdos1189.Shell.Hull
open Finset Low
open scoped Classical
noncomputable section

variable {x d m i j y p q N : ℕ} {S : Finset ℕ}


/-! Each label that passes the test really occurs, already at equality
in the slot lower bound for the period of a witnessing subfamily. -/

theorem adjoin (a : y ∈ labels x) (b : y ∉ base x) :
    ∃ S, IsIrreducibleCoveringSet S ∧ (∀ i ∈ S, i ≤ x) ∧ S ⊆ insert y (base x) ∧
      y ∈ S ∧ S.card = cost (period S)+1 := by
  obtain ⟨S,s,g⟩ := reduce_to_irreducible (completes a b)
  have f : S ⊆ insert y (base x) := s.trans (insert_subset_insert _ (filter_subset _ _))
  have u := forced g f
  refine ⟨S,g,fun i l => ?_,f,?_,u.2⟩
  · rcases mem_insert.mp (s l) with rfl|v
    · exact (mem_labels.mp a).2.1
    exact (mem_filter.mp v).2
  · rw [u.1]
    exact mem_insert_self _ _

theorem sufficient (e : d ∈ labels x) :
    ∃ S, IsIrreducibleCoveringSet S ∧ d ∈ S ∧ (∀ i ∈ S, i ≤ x) ∧
      S.card = cost (period S)+1 := by
  by_cases a : d ∈ base x
  · obtain ⟨p,hp,j,i,_,u,v,rfl⟩ := mem_base.mp a
    obtain ⟨_,_,w,f⟩ := mem_labels.mp e
    have cap := f p hp _ (Nat.succ_pos j) (dvd_mul_right _ _)
    by_cases c : 2 < p^(j+1)
    · obtain ⟨S,g,h,s,_,b⟩ := adjoin (extra_in hp (Nat.succ_pos j) cap w)
        (extra_out hp (Nat.succ_pos j) c)
      exact ⟨_,g,mandatory g s hp (Nat.succ_pos j) (dvd_mul_right _ _) u v,h,b⟩
    have z : p ≤ p^(j+1) := Nat.le_self_pow (Nat.succ_ne_zero j) p
    have b := hp.two_le
    have t : p^(j+1) = 2 := by omega
    obtain ⟨S,g,h,s,_,r⟩ := adjoin (extra_in Nat.prime_two (show 0 < 2 by decide) w w)
      (extra_out Nat.prime_two (by decide : 0 < 2) (by decide))
    exact ⟨_,g,mandatory g s hp (Nat.succ_pos j) (by rw [t]; decide) u v,h,r⟩
  · obtain ⟨S,g,h,_,l,r⟩ := adjoin e a
    exact ⟨S,g,l,h,r⟩

theorem exact_labels (x d : ℕ) : d ∈ labels x ↔
    ∃ S, IsIrreducibleCoveringSet S ∧ d ∈ S ∧ ∀ i ∈ S, i ≤ x := by
  constructor
  · intro l
    obtain ⟨S,g,u,r,_⟩ := sufficient l
    exact ⟨S,g,u,r⟩
  · rintro ⟨_,g,u,r⟩
    exact necessary g r u

theorem attainable {y : ℕ} : y ∈ labels y ↔
    ∃ S, IsIrreducibleCoveringSet S ∧ IsGreatest (S : Set ℕ) y ∧
      S.card = cost (period S)+1 := by
  constructor
  · intro h
    obtain ⟨S,g,l,r,c⟩ := sufficient h
    exact ⟨S,g,⟨l,fun _ a => r _ a⟩,c⟩
  · rintro ⟨_,g,r,_⟩
    exact necessary g (fun _ a => r.2 a) r.1

end
end Erdos1189.Shell.Hull
