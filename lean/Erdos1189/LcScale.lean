import Erdos1189.LbTest
import Erdos1189.PeriodScale
import Erdos1189.FoPairs
import Erdos1189.FbBill

/-! No assumption that the period, split generation or point checks
are free. All three are absorbed before the final comparison. -/
namespace Erdos1189.Sieved.Meter
open Finset Grid Fixed Shell Filter
open scoped Classical

variable {k s w n a b p q : ℕ}

private theorem plus_cap (l : 1 ≤ k) (h : a ≤ 2^(p*k)) (g : b ≤ 2^(q*k)) :
    a + b ≤ 2^((p+q+1)*k) := by
  have x : p*k ≤ (p+q)*k := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have y : q*k ≤ (p+q)*k := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  have t := Nat.add_le_add (h.trans (Nat.pow_le_pow_right (by decide) x))
    (g.trans (Nat.pow_le_pow_right (by decide) y))
  rw [← two_mul,← pow_succ'] at t
  exact t.trans (Nat.pow_le_pow_right (by decide) (by rw [add_mul _ 1,one_mul]; omega))

private theorem times_cap (h : a ≤ 2^(p*k)) (g : b ≤ 2^(q*k)) :
    a * b ≤ 2^((p+q)*k) := by
  rw [add_mul,pow_add]
  exact Nat.mul_le_mul h g

theorem single_scale (l : 1 ≤ k) (u : s ≤ 4*k) (t : w ≤ 4*k)
    (r : n ≤ 2^(256 * Nat.sqrt (4*k))) :
    1 + 2*(headers s w + rectangle s n) ≤ (2^1100)^k := by
  have a : s ≤ 2^(4*k) := u.trans Nat.lt_two_pow_self.le
  have b : w ≤ 2^(4*k) := t.trans Nat.lt_two_pow_self.le
  have c : n ≤ 2^(1024*k) := r.trans (Nat.pow_le_pow_right (by decide) (by
    have := Nat.sqrt_le_self (4*k)
    omega))
  have d : 2^s ≤ 2^(4*k) := Nat.pow_le_pow_right (by decide) u
  have j : 2 ≤ 2^(1*k) := by rw [one_mul]; exact Nat.le_self_pow (by omega) _
  have i : 1 ≤ 2^(1*k) := le_trans (by decide) j
  have e := plus_cap l a i
  have f := plus_cap l j (times_cap a (plus_cap l i (times_cap b (times_cap j d))))
  have g := plus_cap l (times_cap j e) (times_cap (plus_cap l c i) (times_cap e e))
  rw [headers,rectangle,sq,← pow_mul]
  exact (plus_cap l i (times_cap j (plus_cap l f g))).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide)))

theorem test_scale {D : Mask} (l : 5 ≤ k) (big : 2 < width k)
    (s : finalStock k ⊆ Icc 1 (4*k)) (t : D ⊆ finalStock k)
    (periods : ∀ U ⊆ pool (4*k), period U ≤ 2^(256 * Nat.sqrt (4*k))) :
    (test k D).2 ≤ (2^1100)^k * (centerVisits k D + forkVisits k D) := by
  have pos : ∀ x ∈ D, 0 < x := fun _ h => (mem_Icc.mp (s (t h))).1
  have v := center_one k D pos
  have p := periods D (t.trans ((pool_mono (Fo.height_upper l s)).trans (Hull.sub _)))
  have d := (card_le_card (t.trans s)).trans (by rw [Nat.card_Icc]; omega : (Icc 1 (4*k)).card ≤ 4*k)
  have e := single_scale (by omega) d (width_le_box l big) p
  let V := centerVisits k D + forkVisits k D
  have o : 0 < V := v.trans (Nat.le_add_right ..)
  refine (test_bound k D pos).trans (le_trans ?_ (Nat.mul_le_mul_right V e))
  rw [add_mul 1,one_mul,mul_assoc,add_mul (headers _ _)]
  exact Nat.add_le_add o (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ o) _))

end Erdos1189.Sieved.Meter
