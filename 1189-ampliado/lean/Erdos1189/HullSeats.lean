import Erdos1189.HullCap

namespace Erdos1189.Shell.Hull
open Finset Low
open scoped Classical
noncomputable section

variable {x d m i j y p q N : ℕ} {S : Finset ℕ}


/-! Add at most one label to the standard lower rows. Every
irreducible core then fills every slot of its own period. -/

def seats (N : ℕ) := univ.image (slotMod (N:=N))

theorem in_seats (z : N ≠ 0) (hp : p.Prime) (a : 0 < j) (h : p^j ∣ N)
    (u : 0 < i) (v : i < p) : p^j*i ∈ seats N := by
  have t := (hp.pow_dvd_iff_le_factorization z).mp h
  have r : p ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p a.ne').trans h,z⟩
  let w : Place N := ⟨⟨p,r⟩,⟨j-1,by change j-1 < N.factorization p; omega⟩⟩
  have b : i-1 < Fintype.card (Alphabet w) - 1 := by
    rw [show Fintype.card (Alphabet w) = p from Fintype.card_fin _]
    omega
  refine mem_image.mpr ⟨⟨w,⟨i-1,b⟩⟩,mem_univ _,?_⟩
  change p ^ (j-1+1) * (i-1+1) = _
  rw [Nat.sub_add_cancel a,Nat.sub_add_cancel u]

theorem seats_card (N : ℕ) : (seats N).card ≤ cost N := by
  refine card_image_le.trans ?_
  rw [cost_eq_slots]
  simp only [Slot,card_univ,Fintype.card_sigma,Fintype.card_fin,le_refl]

theorem forced (g : IsIrreducibleCoveringSet S) (s : S ⊆ insert y (base x)) :
    S = insert y (seats (period S)) ∧ S.card = cost (period S) + 1 := by
  have u : S ⊆ insert y (seats (period S)) := by
    intro m l
    rcases mem_insert.mp (s l) with rfl|b
    · exact mem_insert_self _ _
    obtain ⟨p,hp,j,i,_,a,v,e⟩ := mem_base.mp b
    subst m
    exact mem_insert_of_mem (in_seats (period_ne g.1.1) hp (Nat.succ_pos j)
      ((dvd_mul_right _ _).trans (divides_period l)) a v)
  have f := (card_insert_le y (seats (period S))).trans (Nat.succ_le_succ (seats_card _))
  have t := simpson g
  exact ⟨eq_of_subset_of_card_le u (f.trans t),le_antisymm ((card_le_card u).trans f) t⟩

theorem mandatory (g : IsIrreducibleCoveringSet S) (s : S ⊆ insert y (base x))
    (hp : p.Prime) (a : 0 < j) (h : p^j ∣ y) (u : 0 < i) (v : i < p) :
    p^j*i ∈ S := by
  have e := (forced g s).1
  have h' : y ∈ S := e.symm ▸ mem_insert_self _ _
  rw [e]
  exact mem_insert_of_mem (in_seats (period_ne g.1.1) hp a (h.trans (divides_period h')) u v)

end
end Erdos1189.Shell.Hull
