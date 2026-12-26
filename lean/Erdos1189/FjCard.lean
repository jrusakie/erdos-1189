import Erdos1189.FjVisits

namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

variable {k N : ℕ} {D : Mask} {i : Piece}

namespace Fj

theorem family_card (s : D ⊆ Icc 1 (4*k)) (c : D.card ≤ N) :
    (family k D i).card ≤ (N+1) + (2^(64*threshold k) + 2^(64*threshold k)) := by
  have pow : (block k D i).powerset.card ≤ 2^(64*threshold k) := by
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (block_card_le s)
  refine (card_union_le _ _).trans (Nat.add_le_add (prefixes_card
    ((card_le_card sdiff_subset).trans c)) ?_)
  exact (card_union_le _ _).trans (Nat.add_le_add pow
    (card_image_le.trans ((card_filter_le _ _).trans pow)))

theorem overhead {P : ℕ} (p : 0 < P) (N : ℕ) :
    (N+1) + N*((N+1)+(P+P)) ≤ (N+2)^2 * P := calc
  _ = (N+1)^2 + (2*N)*P := by ring
  _ ≤ (N+1)^2*P + (2*N)*P := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ p) _
  _ = ((N+1)^2 + 2*N)*P := by rw [add_mul]
  _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.le_add_right _ 3).trans_eq (by ring))

theorem bases_card (s : D ⊆ Icc 1 (4*k)) (c : D.card ≤ N) :
    (bases k D).card ≤ (N+2)^2 * 2^(64*threshold k) := by
  have pi : (pieces k D).card ≤ N := card_image_le.trans c
  refine (card_union_le _ _).trans (le_trans ?_ (overhead (by positivity) N))
  exact Nat.add_le_add (prefixes_card c)
    ((union_bound (fun _ _ => family_card s c)).trans (Nat.mul_le_mul_right _ pi))

end Fj

theorem outline_cubic (s : D ⊆ Icc 1 (4*k)) (c : D.card ≤ N) :
    (outline k D).card ≤ (N+2)^3 * 2^(64*threshold k) := by
  refine (Fj.deleted_card (fun _ h => Fj.bases_subset h) c).trans ?_
  refine (Nat.mul_le_mul (Fj.bases_card s c) (by omega : N+1 ≤ N+2)).trans_eq ?_
  ring

theorem outline_card (s : D ⊆ Icc 1 (4*k)) (c : D.card ≤ N) :
    (outline k D).card ≤ (N+2)^8 * 2^(64*threshold k) :=
  (outline_cubic s c).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide)))

end
end Erdos1189.Fixed
