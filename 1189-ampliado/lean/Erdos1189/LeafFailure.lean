import Erdos1189.LeafCut
/-! Four cuts, two in each parity, already contradict coverage. -/
namespace Erdos1189.Camino
open Finset
variable {x y d k p n s : ℕ} {a : ℕ → ℕ} {U X Y : Finset ℕ}

theorem halves (a : ℕ → ℕ) (u : 2 ∣ d) (v : s < 2) :
    gate a s d + gate a (1-s) d = 1 := by
  unfold gate
  split_ifs <;> omega

theorem false_cover (h : Covers a) : False := by
  let s := a 6%2
  have w : s < 2 := Nat.mod_lt _ (by decide)
  have o : 1-s < 2 := by omega
  have t0 := either (X:={4,8,12}) (Y:={3,6,9,18,24,36,72}) h o (by decide)
  have t1 := either (X:={4,8,24,72}) (Y:={3,6,9,12,18,36}) h o (by decide)
  have t2 := either (X:={4,8,12,24,36,72}) (Y:={3,6,9,18}) h w (by decide)
  have t3 := either (X:={4,8,12,24}) (Y:={3,6,9,18,36,72}) h w (by decide)
  have j : gate a s 6 = 1 := by simp [gate,s]
  have u : gate a s 3 = 1 ∧ gate a (1-s) 3 = 1 ∧
      gate a s 9 = 1 ∧ gate a (1-s) 9 = 1 := by norm_num [gate]
  have e6 := halves a (d:=6) (by decide) w
  have e4 := halves a (d:=4) (by decide) w
  have e8 := halves a (d:=8) (by decide) w
  have e12 := halves a (d:=12) (by decide) w
  have e18 := halves a (d:=18) (by decide) w
  have e24 := halves a (d:=24) (by decide) w
  have e36 := halves a (d:=36) (by decide) w
  have e72 := halves a (d:=72) (by decide) w
  norm_num [sum_insert,pay] at t0 t1 t2 t3
  omega

theorem loses : ¬ IsCoveringSet group := by
  intro h
  obtain ⟨_,v⟩ := rectangles h
  exact false_cover v

end Erdos1189.Camino
