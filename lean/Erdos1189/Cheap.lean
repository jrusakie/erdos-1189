import Erdos1189.LocalSize

/-! Saving simultaneous powers on many labels. A divisor in [y,b]
is sufficient. It need not be prime. -/
namespace Erdos1189.Grid
open Finset

theorem cuts_card (b : ℕ) : (cuts b).card ≤ (b+1)^2 := by
  have hb : (Icc 2 b).card ≤ b+1 := by rw [Nat.card_Icc]; omega
  rw [sq]
  exact (card_biUnion_le_card_mul _ _ (b+1) (fun p hp => card_image_le.trans
    ((card_range p).le.trans ((mem_Icc.mp hp).2.trans (Nat.le_succ _))))).trans
    (Nat.mul_le_mul_right _ hb)

theorem allowance {k : ℕ} (big : 3 ≤ width k) :
    4*((cuts (width k)).card*(threshold k-1)) ≤ k := by
  let b := width k
  have le : 4*(cuts b).card ≤ (b+1)^3 := by
    rw [pow_succ']
    exact Nat.mul_le_mul (show 4 ≤ b+1 from Nat.succ_le_succ big) (cuts_card _)
  rw [← mul_assoc,threshold,Nat.add_sub_cancel_left]
  exact (Nat.mul_le_mul_right _ le).trans (Nat.mul_div_le ..)

theorem cheap_product {S B : Mask} {D : Finset Cut} {k x b y : ℕ}
    (hy : 2 ≤ y) (xy : y ≤ x) (sx : ∀ d ∈ S, d ≤ x)
    (sk : S.card ≤ k) (bb : 4*B.card ≤ k)
    (small : 4*(S.filter (fun d => ¬hasDiv b y d)).card ≤ k) :
    (∏ d ∈ S, (limited (charge (cuts b) D) B d).card) * y^(k/2) ≤ x^k := by
  let T := S.filter (hasDiv b y)
  let A := T \ B
  let F d := (limited (charge (cuts b) D) B d).card
  have sa : A ⊆ S := sdiff_subset.trans (filter_subset _ _)
  have length : k/2 ≤ A.card + (k-S.card) := by
    have e : T.card + (S.filter (fun d => ¬hasDiv b y d)).card = S.card :=
      card_filter_add_card_filter_not ..
    have l : T.card ≤ A.card + B.card := card_le_card_sdiff_add_card
    omega
  have dob (d) (hd : d ∈ A) : F d*y ≤ x := by
    obtain ⟨hd,hn⟩ := mem_sdiff.mp hd
    obtain ⟨sd,t,ht,dv⟩ := mem_filter.mp hd
    obtain ⟨yt,tb⟩ := mem_Icc.mp ht
    have u : F d ≤ d/t := by
      unfold F limited
      rw [ite_eq_right hn]
      exact unpaid_bound _ (hy.trans yt) tb dv
    exact (Nat.mul_le_mul u yt).trans ((Nat.div_mul_le_self d t).trans (sx _ sd))
  have g : (∏ d ∈ S, F d) * y^A.card ≤ x^S.card := by
    let V (d : ℕ) := if d ∈ A then y else 1
    have eq : (∏ d ∈ S, V d) = y^A.card := by
      have hh : S.filter (· ∈ A) = A := by ext d; simp; exact fun h => sa h
      unfold V
      rw [← prod_filter, hh, prod_const]
    rw [← eq,← prod_mul_distrib]
    apply prod_le_pow_card
    intro d sd
    unfold V
    split
    · exact dob d ‹_›
    · rw [mul_one]
      exact (limited_le _ _ _).trans (sx d sd)
  calc
    _ ≤ (∏ d ∈ S, F d) * y^(A.card + (k-S.card)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) length)
    _ ≤ x^S.card * x^(k-S.card) := by
      rw [pow_add,← mul_assoc]
      exact Nat.mul_le_mul g (Nat.pow_le_pow_left xy _)
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le sk]

theorem concentrated_bound {U : Mask} {k x y A : ℕ}
    (W : Mask) (D : Finset Cut) (sub : U ⊆ Icc 1 x)
    (hy : 2 ≤ y) (hl : 1 ≤ Real.log (y : ℝ)) (xy : y ≤ x)
    (a : 0 < A) (cx : 16*x ≤ A*k)
    (hr : y * y^A ≤ width k) (hx : (y^A).factorial^2 ≤ x) :
    (table W U full (charge (cuts (width k)) D) k
      ((cuts (width k)).card*(threshold k-1))).card * y^(k/2) ≤ 4^U.card*x^k := by
  have big : 3 ≤ width k :=
    (show 3 ≤ y*y^A from (by decide : 3 ≤ 2*2).trans
      (Nat.mul_le_mul hy (hy.trans (Nat.le_self_pow a.ne' _)))).trans hr
  apply entries_bound
  intro S hs sk B hb be
  have bd := (Nat.mul_le_mul_left 4 be).trans (allowance big)
  refine cheap_product hy xy (fun d hd => (mem_Icc.mp (sub (hs hd))).2) sk bd ?_
  apply Nat.le_of_mul_le_mul_left _ a
  rw [mul_left_comm A 4]
  exact (Nat.mul_le_mul_left 4 (few_bad (hs.trans sub) (by omega : 0 < y)
    hl a hr hx)).trans (by omega)

end Erdos1189.Grid
