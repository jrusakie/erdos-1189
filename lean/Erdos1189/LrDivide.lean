import Erdos1189.LaGuard
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! The two assignments of a role are visited separately, including
the leaves rejected by the quota test. The power set appears only
in the proof of the counter identity. -/
namespace Erdos1189.Sieved.Meter.Route
open Finset Grid Fixed
open scoped Classical

def divide (pay : Mask → Tally) : List ℕ → Mask → Tally
  | [],P =>
    let z := pay P
    (z.1,1+z.2)
  | d::ds,P =>
    let a := divide pay ds (insert d P)
    let b := divide pay ds P
    (a.1 ∪ b.1,1+a.2+b.2)

theorem divide_votes (pay : Mask → Tally) (ds : List ℕ) (P : Mask) :
    (divide pay ds P).1 = Gc.divide (fun S => (pay S).1) ds P := by
  induction ds generalizing P with
  | nil => rfl
  | cons d ds ih => simp only [divide,Gc.divide,ih]

theorem divide_count (pay : Mask → Tally) (ds : List ℕ) (P : Mask)
    (nd : ds.Nodup) :
    (divide pay ds P).2 + 1 =
      2 * 2^ds.length + ∑ U ∈ ds.toFinset.powerset, (pay (P ∪ U)).2 := by
  induction ds generalizing P with
  | nil => simp [divide]; omega
  | cons d ds ih =>
    obtain ⟨out,n⟩ := List.nodup_cons.mp nd
    have ne : d ∉ ds.toFinset := by simpa using out
    have a := ih (insert d P) n
    have b := ih P n
    rw [divide,List.length_cons,pow_succ,List.toFinset_cons,sum_powerset_insert ne]
    simp only [insert_union,union_insert] at a ⊢
    omega

theorem divide_cost (pay : Mask → Tally) (ds : List ℕ) (P : Mask)
    (nd : ds.Nodup) :
    (divide pay ds P).2 ≤
      2 * 2^ds.length + ∑ U ∈ ds.toFinset.powerset, (pay (P ∪ U)).2 :=
  (Nat.le_succ _).trans_eq (divide_count pay ds P nd)

end Erdos1189.Sieved.Meter.Route
