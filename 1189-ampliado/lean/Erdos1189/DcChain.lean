import Erdos1189.DcBox

/-! On every proper subset of a cycle the surviving words can be chosen
to differ everywhere. -/
namespace Erdos1189.Dense.Dc
open Finset
open scoped Classical
noncomputable section

variable {S U : Scope} {p i j : ℕ}

theorem bead_value (S : Scope) (h : 0 < S.card) (j : ℕ) :
    bead S j = ((enumerate S).symm ⟨j % S.card,Nat.mod_lt _ h⟩).val := by
  simp [bead,h]

theorem bead_mem (h : 0 < S.card) (j : ℕ) : bead S j ∈ S := by
  rw [bead_value S h]
  exact Subtype.property _

theorem bead_onto (hp : p ∈ S) : ∃ j < S.card, bead S j = p := by
  let i := enumerate S ⟨p,hp⟩
  refine ⟨i.val,i.isLt,?_⟩
  have pos : 0 < S.card := card_pos.mpr ⟨p,hp⟩
  rw [bead_value S pos, show (⟨i.val % S.card,Nat.mod_lt _ pos⟩ : Fin S.card) = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
  exact congrArg Subtype.val ((enumerate S).symm_apply_apply ⟨p,hp⟩)

theorem bead_same (h : 0 < S.card) :
    bead S i = bead S j ↔ i % S.card = j % S.card := by
  rw [bead_value S h,bead_value S h]
  constructor
  · intro e
    exact congrArg Fin.val ((enumerate S).symm.injective (Subtype.ext e))
  intro e
  congr 2
  exact Fin.ext e

theorem bead_inj (hi : i < S.card) (hj : j < S.card) (e : bead S i = bead S j) :
    i = j := by
  have a := (bead_same (by omega : 0 < S.card)).mp e
  rwa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at a

theorem bead_succ_mod (hi : i < S.card) :
    (i+1) % S.card = if i+1 = S.card then 0 else i+1 := by
  split
  · rename_i h
    rw [h,Nat.mod_self]
  exact Nat.mod_eq_of_lt (by omega)

theorem bead_succ_inj (hi : i < S.card) (hj : j < S.card)
    (e : bead S (i+1) = bead S (j+1)) : i = j := by
  have a := (bead_same (by omega : 0 < S.card)).mp e
  rw [bead_succ_mod hi,bead_succ_mod hj] at a
  split_ifs at a <;> omega

theorem bead_diff (h : 2 ≤ S.card) (hi : i < S.card) : bead S i ≠ bead S (i+1) := by
  rw [Ne,bead_same (by omega),Nat.mod_eq_of_lt hi,bead_succ_mod hi]
  split <;> omega

theorem bead_end (h : 0 < S.card) : bead S S.card = bead S 0 := by
  simp [bead_same h]

theorem chain_start (hs : U ⊂ S) (hne : U.Nonempty) :
    ∃ p ∈ U, ∀ j < S.card, bead S (j+1) = p → bead S j ∉ U := by
  by_contra! h
  have closed (j : ℕ) (hj : j < S.card) (m : bead S (j+1) ∈ U) :
      bead S j ∈ U := by
    obtain ⟨k,hk,e,n⟩ := h _ m
    rwa [← bead_succ_inj hk hj e]
  have descend (k : ℕ) (hk : k ≤ S.card) (m : bead S k ∈ U) :
      ∀ j ≤ k, bead S j ∈ U := by
    induction k with
    | zero => intro j hj; simpa [Nat.eq_zero_of_le_zero hj] using m
    | succ k ih =>
      intro j hj
      rcases eq_or_lt_of_le hj with e|e
      · rwa [e]
      exact ih (by omega) (closed k hk m) j (by omega)
  obtain ⟨p,hp⟩ := hne
  obtain ⟨k,hk,eq⟩ := bead_onto (hs.1 hp)
  have last : bead S S.card ∈ U := by
    rw [bead_end (by omega)]
    exact descend k hk.le (eq.symm ▸ hp) 0 (Nat.zero_le _)
  apply hs.2
  intro q hq
  obtain ⟨j,hj,e⟩ := bead_onto hq
  rw [← e]
  exact descend S.card le_rfl last j hj.le

end
end Erdos1189.Dense.Dc
