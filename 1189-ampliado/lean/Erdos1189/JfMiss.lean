import Erdos1189.JeRun
import Erdos1189.HhClimb

namespace Erdos1189.Sieved
open Finset Grid
open scoped Classical

namespace Pruned
open Transport Direct Split Tiling Shell Fixed
variable {k x n m q b j z : ℕ} {R D A U G F S H : Mask} {B C : Rect} {f : Probe}

/-! A failed full-list scan is either at a root or just below a
wide split. Successful descent cannot create a new failed list.
There is no assertion here about the deletion bits of a successful
scan. Intervals occur only on the proof side. -/
noncomputable def toll (k : ℕ) (U D : Mask) :=
  if D ∈ layers U (Fixed.edge k) then (U.card + 3)^2 else 0

theorem single (t : FixedTest f) (v : ∀ i ∈ D, 1 < i) (k : ℕ) :
    (gate f k D).2.2 ≤ 1 := by
  rw [miss_eq t v]
  split <;> decide

theorem child_miss (t : FixedTest f) (l : 5 ≤ k) (v : ∀ i ∈ D, 1 < i)
    (s : D ⊆ U) (r : Good k R D) (z : (gate f k D).1.1 = some G) :
    ∑ B ∈ kept k G R D (gate f k D).2.1, (gate f k B.2).2.2 ≤ toll k U D := by
  have a := z
  rw [gate_eq r.1.2.2] at a
  have g := (node_some t l v r.1.2.2 a).1
  let T := kept k G R D (gate f k D).2.1
  have j : T ⊆ forks k G R D := fun _ h => ((kept_spec t l v r z).mp h).1
  have val (B) (y : B ∈ T) : ∀ i ∈ B.2, 1 < i :=
    fun i m => v i ((fork_sub g (j y)).2.1 m)
  by_cases h : Fixed.edge k < D.card
  · have u := mem_layers.mpr ⟨s,h.le,r.2.1⟩
    rw [toll,ite_eq_left u]
    have w : (∑ B ∈ T, (gate f k B.2).2.2) ≤ ∑ _B ∈ T, 1 :=
      sum_le_sum fun B y => single t (val B y) k
    rw [sum_const,smul_eq_mul,mul_one] at w
    have e := w.trans (((card_le_card j).trans (fork_count g)).trans (card_le_card s))
    exact e.trans (le_trans (Nat.le_add_right _ _)
      (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  have p : ∀ B ∈ T, (gate f k B.2).2.2 = 0 := by
    intro B y
    have m := (((kept_spec t l v r z).mp y).2.resolve_left h)
    simp [miss_eq t (val B y),m]
  rw [sum_eq_zero p]
  exact Nat.zero_le _

attribute [local irreducible] gather2 travel

theorem travel_miss (t : FixedTest f) (l : 5 ≤ k) (v : ∀ i ∈ D, 1 < i)
    (s : D ⊆ U) (r : Good k R D) :
    (travel f k n R D).2 ≤ (gate f k D).2.2 + ∑ V ∈ band R D, toll k U V := by
  induction n generalizing D R with
  | zero => simp [travel]
  | succ n ih =>
    rw [travel]
    dsimp only
    split
    · exact Nat.le_add_right _ _
    next G z =>
      split
      · exact Nat.le_add_right _ _
      · have a := z
        rw [gate_eq r.1.2.2] at a
        have g := (node_some t l v r.1.2.2 a).1
        let T := kept k G R D (gate f k D).2.1
        have j : T ⊆ forks k G R D := fun _ h => ((kept_spec t l v r z).mp h).1
        have u : (∑ B ∈ T, (travel f k n B.1 B.2).2) ≤
            (∑ B ∈ T, (gate f k B.2).2.2) + ∑ B ∈ T, ∑ V ∈ interior B, toll k U V := by
          rw [← sum_add_distrib]
          refine sum_le_sum fun B y => ?_
          have sub := (fork_sub g (j y)).2.1
          exact ih (fun _ m => v _ (sub m)) (sub.trans s) (fork_good r.2.2 (j y))
        simp only [gather2_count]
        refine Nat.add_le_add_left (u.trans ?_) _
        exact le_trans (Nat.add_le_add (child_miss t l v s r z) (sum_le_sum_of_subset j))
          (fork_sum r.1.1 g (toll k U) k)

end Pruned

end Erdos1189.Sieved
