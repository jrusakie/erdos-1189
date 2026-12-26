import Erdos1189.KaSeparate

namespace Erdos1189.Dense
open Finset Filter Dc Ka Kc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {s : Selector} {d : Choice} {q : ℕ}

theorem Placed.budget (h : r.Placed s) :
    2 * ((s.Z-r.z.V.card) + (∑ q ∈ r.z.Q, (q-r.z.V.card)) +
      (∑ v ∈ r.z.V, (r.G v - 1))) < s.H := by
  have large := h.good.largeN
  have ge := h.good.ge
  have pos := h.good.field.pos
  let L := 200*r.z.D-4
  have t : s.Z ≤ r.z.n^L :=
    h.Z.2.2.trans (Nat.pow_le_pow_right pos (by unfold L; omega))
  have a : ∑ q ∈ r.z.Q, (q-r.z.V.card) ≤ r.z.n^L := by
    refine (sum_le_sum (g:=fun _ => r.z.n)
      (fun q hq => (Nat.sub_le ..).trans (h.good.Qprime hq).2)).trans ?_
    rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    refine (Nat.mul_le_mul_right _ h.good.Qcard).trans ?_
    rw [←sq]
    exact Nat.pow_le_pow_right pos (by unfold L; omega)
  have b : ∑ v ∈ r.z.V, (r.G v-1) ≤ r.z.n^L := by
    refine (sum_le_sum (g:=fun _ => r.z.n^(200*r.z.D-5))
      (fun v hv => (Nat.sub_le ..).trans (h.good.high.gbounds v hv).2.2)).trans ?_
    rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    refine (Nat.mul_le_mul_right _ (show r.z.V.card ≤ r.z.n by omega)).trans ?_
    rw [←pow_succ']
    exact Nat.pow_le_pow_right pos (by unfold L; omega)
  apply lt_of_le_of_lt _ h.H.2.1
  calc
    _ ≤ 6 * r.z.n^L := by omega
    _ ≤ r.z.n^(L+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ r.z.n^(200*r.z.D) := Nat.pow_le_pow_right pos (by unfold L; omega)

theorem Placed.test (h : r.Placed s) (hq : q ∈ r.z.Q) :
    2 * ((s.Z-r.z.V.card)+(q-r.z.V.card)+r.z.V.card) < s.Hq q := by
  have large := h.good.largeN
  have ge := h.good.ge
  have t : r.z.n ≤ r.z.n^5 := Nat.le_self_pow (by decide) _
  have := h.Z.2.2
  have := (h.good.Qprime hq).2
  apply lt_of_le_of_lt _ (h.Hq hq).2.1
  calc
    _ ≤ 6 * r.z.n^5 := by omega
    _ ≤ r.z.n^(5+1) := by rw [pow_succ' _ 5]; exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ r.z.n^(200*r.z.D) := Nat.pow_le_pow_right h.good.field.pos (by omega)

theorem Running.free (h : r.Running d) (k) (u : (r.activeData d).Used k) :
    (r.activeData d).key k ∉ (r.activeData d).M ∪ (r.activeData d).primes := by
  rw [active_marks]
  exact fun m => h.key_free k u ((union_subset_union r.z.Qsub Subset.rfl) m)

end Rig
end
end Erdos1189.Dense
