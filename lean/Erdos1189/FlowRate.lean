import Erdos1189.ZoneAccounting
/-! Finite saving for the streaming costs, including every orientation
and every cut. This time the counts concern partial placements. -/
namespace Erdos1189.Grid.Stream
open Finset Fusion
variable {A B P Q L R : Demand} {a b : Atom} {c : Price} {k x n K E i m : ℕ}
    {W H U V S D : Mask} {j : Cut} {f : Need}
theorem charged_bound {U : Mask} {k x y A : ℕ}
    (D : Finset Cut) (sub : U ⊆ Icc 1 x)
    (hy : 2 ≤ y) (hl : 1 ≤ Real.log (y : ℝ)) (xy : y ≤ x)
    (a : 0 < A) (cx : 16*x ≤ A*k)
    (hr : y * y^A ≤ width k) (hx : (y^A).factorial^2 ≤ x) :
    (count (charge (cuts (width k)) D) k
      ((cuts (width k)).card*(threshold k-1)) U) * y^(k/2) ≤ 4^U.card*x^k := by
  have big : 3 ≤ width k :=
    (show 3 ≤ y*y^A from (by decide : 3 ≤ 2*2).trans
      (Nat.mul_le_mul hy (hy.trans (Nat.le_self_pow a.ne' _)))).trans hr
  apply instances
  intro S hs sk B hb be
  have bd := (Nat.mul_le_mul_left 4 be).trans (allowance big)
  refine cheap_product hy xy (fun d hd => (mem_Icc.mp (sub (hs hd))).2) sk bd ?_
  apply Nat.le_of_mul_le_mul_left _ a
  rw [mul_left_comm A 4]
  exact (Nat.mul_le_mul_left 4 (few_bad (hs.trans sub) (by omega : 0 < y)
    hl a hr hx)).trans (by omega)

def oriented (k : ℕ) (U : Mask) (D : Finset Cut) :=
  let J := cuts (width k)
  count (charge J D) k (J.card*(threshold k-1)) U

def meter (k : ℕ) (U : Mask) :=
  let J := cuts (width k)
  (∑ D ∈ J.powerset, oriented k U D) + ∑ _j ∈ J, count zero (k-threshold k) 0 U

theorem meter_bound {U : Mask} {k x y A : ℕ}
    (sub : U ⊆ Icc 1 x)
    (hk : 3 ≤ k) (kx : k ≤ x)
    (hy : 2 ≤ y) (hl : 1 ≤ Real.log (y : ℝ))
    (a : 0 < A) (cx : 16*x ≤ A*k) (hr : y * y^A ≤ width k) :
    meter k U * y^(k/16) ≤
      (2^(cuts (width k)).card + 4*(cuts (width k)).card) * (16^U.card * x^k) := by
  let J := cuts (width k)
  have yw : y ≤ width k := (Nat.le_mul_of_pos_right _ (by positivity : 0 < y^A)).trans hr
  have rw' : y^A ≤ width k := (Nat.le_mul_of_pos_left _ (by omega : 0 < y)).trans hr
  have big : 2 < width k :=
    (show 2 < y*y^A from (by decide : 2 < 2*2).trans_le
      (Nat.mul_le_mul hy (hy.trans (Nat.le_self_pow a.ne' _)))).trans_le hr
  have hx := factorial_fits big kx hk rw'
  have xy : y ≤ x :=
    (Nat.le_self_pow a.ne' y).trans ((Nat.self_le_factorial _).trans
      ((Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans hx))
  have o (D) : oriented k U D * y^(k/16) ≤ 16^U.card * x^k :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < y)
      (by omega : k/16 ≤ k/2))).trans ((charged_bound D sub hy hl xy a cx hr hx).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 4 ≤ 16) _)))
  have d : count zero (k-threshold k) 0 U * y^(k/16) ≤ 4 * (16^U.card*x^k) := by
    refine (Nat.mul_le_mul (plain zero 0 _ sub (by omega))
      (cut_saving big kx hk (by omega) yw)).trans ?_
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel (limit_threshold (by omega : 0 < k))]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 4 ≤ 16) _))
      (Nat.le_mul_of_pos_left _ (by decide))
  unfold meter
  dsimp only
  rw [add_mul,sum_mul,sum_mul,add_mul]
  apply Nat.add_le_add
  · have := sum_le_sum (s:=J.powerset) (fun D _ => o D)
    rwa [sum_const,smul_eq_mul,card_powerset] at this
  · have := sum_le_sum (s:=J) (fun _ _ => d)
    conv_rhs at this => rw [sum_const,smul_eq_mul,←mul_assoc,mul_comm J.card 4]
    exact this

theorem meter_finite {k x y C c : ℕ} {U : Mask} (s : U ⊆ Icc 1 x)
    (hk : 3 ≤ k) (kx : k ≤ x) (xc : x ≤ C*k) (hc : Real.exp 1 ≤ (c:ℝ))
    (hy : 2 ≤ y) (hl : 1 ≤ Real.log (y : ℝ))
    (hr : y * y^(16*C+1) ≤ width k) :
    meter k U * y^(k/16) ≤ (1280 * 16^C * C * c)^k * k.factorial := by
  have b : U.card ≤ C*k := (card_le_card s).trans (by rw [Nat.card_Icc]; omega)
  have big : 2 < width k := (show 2 < y*y^(16*C+1) from (by decide : 2 < 2*2).trans_le
    (Nat.mul_le_mul hy (hy.trans (Nat.le_self_pow (by omega) _)))).trans_le hr
  have cx : 16*x ≤ (16*C+1)*k := by
    rw [add_mul,mul_assoc]
    exact (Nat.mul_le_mul_left 16 xc).trans (Nat.le_add_right ..)
  apply (meter_bound s hk kx hy hl (Nat.succ_pos _) cx hr).trans
  have h1 := primes_cost (cuts_linear big hk) (by omega)
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 16) b
  have h3 := Nat.pow_le_pow_left xc k
  refine (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)).trans ?_
  rw [pow_mul,mul_pow C k]
  calc
    _ ≤ 1280^k * ((16^C)^k * (C^k * (c^k * k.factorial))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pow_factorial hc k)))
    _ = _ := by simp only [mul_pow,mul_assoc]


theorem count_mono (c : Price) (s : V ⊆ U) (t : i ≤ K) :
    count c i E V ≤ count c K E U := by
  apply card_le_card
  intro Q v
  obtain ⟨l,h,u,a,e⟩ := mem_cone.mp v
  refine mem_cone.mpr ⟨?_,h,u,a.trans t,e⟩
  exact good.mpr fun _ m => ⟨s (good.mp l _ m).1,(good.mp l _ m).2⟩

theorem charged_attempts {D : Finset Cut} (s : V ⊆ U) (t : i ≤ k) :
    let J := cuts (width k)
    fee (fun _ => 1) emptyOnly W (charge J D) i (J.card*(threshold k-1)) (i+1) ∅ (stock V) ≤
      oriented k U D := attempts.trans (count_mono _ s t)

theorem split_attempts (s : V ⊆ U) (t : i ≤ k) :
    fee (fun P => count zero ((i-threshold k) - P.card) 0 (inside V j))
      (joinTest V i (i-threshold k) j) W zero (i-threshold k) 0 (i-threshold k+1)
      ∅ (stock (outside V j)) ≤ count zero (k-threshold k) 0 U :=
  (outside_charge _ _ _ _ _).trans (count_mono _ s (Nat.sub_le_sub_right t _))

end Erdos1189.Grid.Stream
