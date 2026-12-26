import Erdos1189.FlowRate
/-! Amortize the streaming charges all the way from subpools to all
height tests actually visited, using the proved linear construction. -/
namespace Erdos1189.Grid.Stream
open Finset Fusion
variable {A B P Q L R : Demand} {a b : Atom} {c : Price} {k x n K E i m : ℕ}
    {W H U V S D : Mask} {j : Cut} {f : Need}

open Transport

def oneBox (k x : ℕ) :=
  Tiling.toll (meter k) k ((pool x).card+1) ∅ (pool x)

theorem one_budget {C c y total : ℕ} (p : total ≤ ∑ U ∈ Tiling.band ∅ (pool x), meter k U)
    (cp : 1 ≤ C) (hx : x ≤ C*k) (hk : 3 ≤ k)
    (hc : Real.exp 1 ≤ (c:ℝ)) (hy : 2 ≤ y) (hl : 1 ≤ Real.log (y : ℝ))
    (hr : y * y^(16*C+1) ≤ width k) :
    total * y^(k/16) ≤ (2^C * (1280 * 16^C * C * c))^k * k.factorial := by
  let V := Tiling.band ∅ (pool x)
  let N := (1280 * 16^C * C * c)^k * k.factorial
  have s : pool x ⊆ Icc 1 (C*k) := by
    intro d m
    obtain ⟨l,u⟩ := mem_Icc.mp (mem_filter.mp m).1
    exact mem_Icc.mpr ⟨by omega,u.trans hx⟩
  have v : V.card ≤ (2^C)^k := by
    have e := card_le_card s
    rw [Nat.card_Icc] at e
    rw [← pow_mul]
    exact (card_filter_le _ _).trans ((card_powerset _).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [mul_pow (2^C),mul_assoc]
  refine (Nat.mul_le_mul_right _ p).trans ?_
  rw [sum_mul]
  have z : ∑ U ∈ V, meter k U * y^(k/16) ≤ ∑ _ ∈ V, N :=
    sum_le_sum fun U m => meter_finite ((Tiling.mem_band.mp m).2.trans s) hk
      (Nat.le_mul_of_pos_left _ cp) le_rfl hc hy hl hr
  rw [sum_const,smul_eq_mul] at z
  exact z.trans (Nat.mul_le_mul_right _ v)

variable (bill : ℕ → ℕ → ℕ) (which : ℕ → ℕ → Option Mask)

def visited (bill : ℕ → ℕ → ℕ) (which : ℕ → ℕ → Option Mask) (k : ℕ) : ℕ → ℕ → ℕ
  | 0,x => bill k x
  | n+1,x =>
    bill k x + match which k x with
    | none => visited bill which k n (2*x)
    | some _ => 0

theorem travel_bound {M L r : ℕ}
    (hm : ∀ k x, (which k x).map Direct.height = orders k x k)
    (a : M ∈ largestModulus k)
    (pay : ∀ x ≤ 2*M, bill k x * r ≤ L) (v : x ≤ 2*M) :
    visited bill which k n x * r ≤ (n+1)*L := by
  induction n generalizing x with
  | zero => simpa only [visited,zero_add,one_mul] using pay _ v
  | succ n ih =>
    rw [visited,add_mul,Nat.succ_mul (n+1) L]
    split
    next t =>
      have s : x < M := by
        by_contra! h
        obtain ⟨B,m,_⟩ := Tiling.sufficient a h
        have et := hm k x
        rw [t,←Tiling.value_eq,Tiling.valueIn,dite_eq_left
          (show (Tiling.initialPool k x).Nonempty from ⟨B,m⟩)] at et
        contradiction
      exact (Nat.add_le_add (pay _ v) (ih (Nat.mul_le_mul_left 2 s.le))).trans (Nat.add_comm _ _).le
    · rw [zero_mul,add_zero]
      exact (pay _ v).trans (Nat.le_add_left _ _)

def amount (k : ℕ) := visited oneBox box k k (k+1)

attribute [local irreducible] erdos_1189.parts.ii.answer visited oneBox meter

theorem any_amount
    (hm : ∀ k x, (which k x).map Direct.height = orders k x k)
    (hb : ∀ k x, bill k x ≤ ∑ U ∈ Tiling.band ∅ (pool x), meter k U) :
    ∃ B C : ℕ, ∀ k : ℕ, 5 ≤ k → ∀ y : ℕ, 2 ≤ y → 1 ≤ Real.log (y : ℝ) →
      y*y^(16*C+1) ≤ width k →
        visited bill which k k (k+1) * y^(k/16) ≤ B^k * k.factorial := by
  obtain ⟨C,p⟩ := pointwise_linear
  obtain ⟨c,hc⟩ := exists_nat_gt (Real.exp 1)
  let H := 2*C+1
  let L := 2^H * (1280 * 16^H * H * c)
  refine ⟨2*L,H,fun k h y t e l => ?_⟩
  let M := (erdos_1189.parts.ii.answer k).1
  have a : M ∈ largestModulus k :=
    (erdos_1189.parts.ii k ((admissible_size k).mpr h)).1.1
  have hi : 2*M ≤ H*k := by
    have u : M ≤ C*k := (p _ h).2
    unfold H
    rw [add_mul,mul_assoc]
    exact (Nat.mul_le_mul_left 2 u).trans (Nat.le_add_right ..)
  have pay : ∀ x ≤ 2*M, bill k x * y^(k/16) ≤ L^k*k.factorial :=
    fun x z => one_budget (hb _ _) (Nat.succ_pos _) (z.trans hi) (by omega) hc.le t e l
  have v := travel_bound bill which (n:=k) hm a pay
    (show k+1 ≤ 2*M from (size_lower a).trans (Nat.le_mul_of_pos_left _ (by decide)))
  rw [mul_pow 2 L,mul_assoc]
  exact v.trans (Nat.mul_le_mul_right _ (show k+1 ≤ 2^k from Nat.lt_two_pow_self))

theorem finite_amount :
    ∃ B C : ℕ, ∀ k : ℕ, 5 ≤ k → ∀ y : ℕ, 2 ≤ y → 1 ≤ Real.log (y : ℝ) →
      y*y^(16*C+1) ≤ width k →
        amount k * y^(k/16) ≤ B^k * k.factorial := by
  exact any_amount oneBox box (fun k x => by rw [box_eq,Tiling.value_eq])
    (fun k x => by rw [oneBox]; exact Tiling.toll_le (meter k) (Direct.pool_labels x) (empty_subset _) k ((pool x).card+1))

end Erdos1189.Grid.Stream
