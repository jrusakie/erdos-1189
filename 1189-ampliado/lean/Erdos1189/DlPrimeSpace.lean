import Erdos1189.DlSeats
import Erdos1189.DlScale
import Mathlib.Data.Fintype.EquivFin

/-! A whole geometric prime interval fits inside each of the
power bands once n exceeds the fixed ratio squared. -/
namespace Erdos1189.Dense.Dl
open Finset Filter
open scoped Classical
noncomputable section

theorem band_enough {a e : ℕ} (C : ℕ) (h : e < a) :
    ∀ᶠ n : ℕ in atTop, C * n^e ≤ (band n a).card := by
  obtain ⟨s₀,full⟩ := Supply.blocks
  obtain ⟨s₁,small⟩ := eventually_atTop.1 (absorb ((32*C)^a) a)
  filter_upwards [eventually_ge_atTop (32^(max s₀ s₁)),eventually_ge_atTop 1024] with n hn big
  have np : 0 < n := by omega
  have ha : 0 < a := by omega
  let s := Nat.log 32 (n^a) + 1
  have hs : max s₀ s₁ ≤ s := by
    apply Nat.le_succ_of_le
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 32) (pow_pos np a).ne').mpr
      (hn.trans (Nat.le_self_pow ha.ne' _))
  have start : n^a < 32^s := Nat.lt_pow_succ_log_self (by decide : 1 < 32) _
  have gap : 32^s ≤ 32*n^a := by
    unfold s
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (pow_pos np a).ne')
  have finish : 32^(s+1) ≤ n^(a+1) := by
    rw [pow_succ',pow_succ' n]
    refine (Nat.mul_le_mul_left _ gap).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ big
  have rent : (s+1)*C ≤ n := by
    apply (Nat.pow_le_pow_iff_left ha.ne').mp
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0 < (32:ℕ)) a)
    calc
      _ = (32*C)^a * (s+1)^a := by rw [mul_pow,mul_pow]; ring
      _ ≤ 32^s := small _ ((le_max_right ..).trans hs)
      _ ≤ 32*n^a := gap
      _ ≤ 32^a*n^a := Nat.mul_le_mul_right _ (Nat.le_self_pow ha.ne' _)
  have incl : Supply.band 32 s ⊆ band n a := by
    intro p hp
    obtain ⟨pr,lt,le⟩ := Supply.mem_band.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨start.trans lt,le.trans finish⟩,pr⟩
  apply le_trans _ (card_le_card incl)
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos s)
  calc
    _ = ((s+1)*C)*n^e := (mul_assoc ..).symm
    _ ≤ n*n^e := Nat.mul_le_mul_right _ rent
    _ = n^(e+1) := (pow_succ' ..).symm
    _ ≤ n^a := Nat.pow_le_pow_right np h
    _ ≤ 32^s := start.le
    _ ≤ _ := full _ ((le_max_left ..).trans hs)

theorem allocate {α : Type} {S : Finset α} {n a : ℕ} (h : S.card ≤ (band n a).card) :
    ∃ f : α → ℕ, (∀ x ∈ S, Nat.Prime (f x) ∧ n^a < f x ∧ f x ≤ n^(a+1)) ∧
      Set.InjOn f S := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card ↥(band n a) by simpa using h)
  let f (x : α) := if h : x ∈ S then (g ⟨x,h⟩).val else 0
  have eq {x : α} (hx : x ∈ S) : f x = (g ⟨x,hx⟩).val := dite_eq_left hx
  refine ⟨f,?_,?_⟩
  · intro x hx
    rw [eq hx]
    obtain ⟨i,p⟩ := mem_filter.mp (g ⟨x,hx⟩).property
    exact ⟨p,mem_Ioc.mp i⟩
  intro x hx y hy e
  rw [eq hx,eq hy] at e
  exact congrArg Subtype.val (g.injective (Subtype.ext e))

end
end Erdos1189.Dense.Dl
