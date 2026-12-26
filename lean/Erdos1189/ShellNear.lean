import Erdos1189.ShellSmall

namespace Erdos1189.Shell
open Finset Filter Topology Grid Transport Direct Split Erdos1189.Dense
open scoped Classical
noncomputable section

variable {k x n m T u : ℕ} {R D A : Mask}


variable {q b : ℕ} {U : Mask}

theorem rank_drop (e : 2*n ≤ 3*k) : 2*n.choose (k+1) ≤ n.choose k := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
  rw [mul_assoc,Nat.choose_succ_right_eq,mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem tail_aux (c : D.card < k+n) (e : 2*D.card ≤ 3*k) :
    (endpoints k D).card ≤ 2*D.card.choose k := by
  induction n generalizing k with
  | zero =>
    have u : endpoints k D = ∅ := by
      apply eq_empty_of_forall_notMem
      intro A a
      obtain ⟨s,r⟩ := mem_filter.mp a
      have l := r.trans (card_le_card (mem_powerset.mp s))
      omega
    simp [u]
  | succ n ih =>
    have s : endpoints k D ⊆ powersetCard k D ∪ endpoints (k+1) D := by
      intro A a
      obtain ⟨t,v⟩ := mem_filter.mp a
      rcases v.eq_or_lt with l|l
      · exact mem_union_left _ (mem_powersetCard.mpr ⟨mem_powerset.mp t,l.symm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨t,l⟩)
    have t := (card_le_card s).trans (card_union_le _ _)
    rw [card_powersetCard] at t
    have r := (ih (k:=k+1) (by omega) (by omega)).trans (rank_drop e)
    omega

theorem tail_bound (e : 2*D.card ≤ 3*k) : (endpoints k D).card ≤ 2*D.card.choose k :=
  tail_aux (n:=D.card+1) (by omega) e

theorem rare_le (a : Icc 2 b ⊆ U) (e : 2*U.card ≤ 3*k) (q : ℕ) :
    (restricted k q b U).card ≤ 2^b + 2^b * (2*(U.card-q).choose k) := by
  let L := Icc 2 b
  let Y := L.powerset.image fun F => U \ F
  let Z := L.powersetCard q
  let H := fun F => endpoints k (U \ F)
  have s : restricted k q b U ⊆ Y ∪ Z.biUnion H := by
    intro D d
    obtain ⟨l,u,v⟩ := mem_filter.mp d
    have t := mem_powerset.mp l
    rcases lt_or_ge (L \ D).card q with c|c
    · exact mem_union_left _ (mem_image.mpr
        ⟨U \ D,mem_powerset.mpr (v c),Finset.sdiff_sdiff_eq_self t⟩)
    obtain ⟨F,f⟩ := powersetCard_nonempty.mpr c
    obtain ⟨r,h⟩ := mem_powersetCard.mp f
    have b : F ⊆ L := r.trans sdiff_subset
    have g : D ⊆ U \ F := fun _ j => mem_sdiff.mpr ⟨t j,fun i => (mem_sdiff.mp (r i)).2 j⟩
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨F,mem_powersetCard.mpr ⟨b,h⟩,mem_filter.mpr ⟨mem_powerset.mpr g,u⟩⟩)
  have r : L.powerset.card ≤ 2^b := by
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (low_card (A:=L) Subset.rfl)
  have z : Z.card ≤ 2^b := le_trans (card_le_card (fun _ m =>
    mem_powerset.mpr (mem_powersetCard.mp m).1 : Z ⊆ L.powerset)) r
  refine (card_le_card s).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans r) ?_))
  refine (card_biUnion_le_card_mul Z H (2*(U.card-q).choose k) ?_).trans
    (Nat.mul_le_mul_right _ z)
  intro F h
  obtain ⟨u,v⟩ := mem_powersetCard.mp h
  have t := card_sdiff_of_subset (u.trans a)
  rw [v] at t
  change (endpoints k (U \ F)).card ≤ _
  rw [←t]
  exact tail_bound (by omega)

end
end Erdos1189.Shell
