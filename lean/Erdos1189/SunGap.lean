import Erdos1189.PacketSums
import Erdos1189.ThreeWeights
/-! The ordinary all-weights condition does not suffice, even for distinct moduli.
The obstruction is that the same subtotals must work together. -/
namespace Erdos1189.Pattern
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {u v : List ℕ} {S T U D : Finset ℕ}
    {L k m i j n r d : ℕ} {b c : Index} {a g : ℕ → ℕ} {f p : Index → ℚ}

variable {w : ℕ → ℕ} {A B C : Finset ℕ} {x y z : ℕ}

theorem six (h : Gives w A (6*x)) (t : Gives w B (6*y)) (l : Gives w C (6*z))
    (d : Disjoint A B) (e : Disjoint A C) (f : Disjoint B C) (m : i ∈ tails x y z) :
    Gives w (A ∪ B ∪ C) (6*i) := by
  apply sums h t l d e f
  simp only [tails,mem_insert,mem_singleton] at m ⊢
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mul_add]

theorem many (a : ℕ → ℕ) :
    ∃ T ⊆ Nine, T.Nonempty ∧ 72 ∣ ∑ i ∈ T, numerator a i := by
  by_contra n
  let w := numerator a
  let A := ({3,4,6} : Finset ℕ)
  let B := ({8,9,12,18,24,36} : Finset ℕ)
  have impossible (i : ℕ) (g : Gives w Nine (6*i)) : ¬12 ∣ i := by
    obtain ⟨T,t,v,e⟩ := g
    intro h
    exact n ⟨T,t,v,e.symm ▸ (Nat.mul_dvd_mul_left 6 h)⟩
  have H (i : ℕ) (g : Gives w A (6*i)) : ¬12 ∣ i := impossible i (g.mono (by decide))
  have J (j : ℕ) (h : Gives w B (6*j)) : ¬12 ∣ j := impossible j (h.mono (by decide))
  have V (i j : ℕ) (g : Gives w A (6*i)) (h : Gives w B (6*j)) : ¬12 ∣ j+i := by
    apply impossible
    rw [mul_add]
    exact (h.join g (by decide)).mono (by decide)
  let m := 4*a 3
  let b := 3*a 4
  let c := 2*a 6
  have P (i : ℕ) (h : i ∈ tails m b c) : Gives w A (6*i) := by
    have X : Gives w {3} (6*m) := by
      rw [show 6*m = w 3 by norm_num [m,w,numerator]; ring]; exact single w _
    have Y : Gives w {4} (6*b) := by
      rw [show 6*b = w 4 by norm_num [b,w,numerator]; ring]; exact single w _
    have Z : Gives w {6} (6*c) := by
      rw [show 6*c = w 6 by norm_num [c,w,numerator]; ring]; exact single w _
    exact (six X Y Z (by decide) (by decide) (by decide) h).mono (by decide)
  obtain ⟨x,l⟩ := binary_packet a
  obtain ⟨y,q⟩ := ternary_packet a
  have r : Gives w {12} (6*a 12) := by
    rw [show 6*a 12 = w 12 by norm_num [w,numerator]; ring]; exact single w _
  refine packed (a:=m) (b:=b) (c:=c) (x:=x) (y:=y) (z:=a 12)
    (dvd_mul_right ..) (dvd_mul_right ..) (dvd_mul_right ..) (fun i s => H i (P i s)) ?_
  intro j u
  have Q : Gives w B (6*j) :=
    (six l q r (by decide) (by decide) (by decide) u).mono (by decide)
  have v (t : ℕ) (h : t ∈ tails m b c) := V _ j (P t h) Q
  unfold avoid
  rw [add_assoc j m b,add_assoc j m c,add_assoc j b c,add_assoc j (m+b) c]
  exact ⟨J j Q,v _ (by simp [tails]),v _ (by simp [tails]),v _ (by simp [tails]),
    v _ (by simp [tails]),v _ (by simp [tails]),v _ (by simp [tails]),v _ (by simp [tails])⟩

theorem plain_insufficient :
    (∀ a : ℕ → ℕ, (groups (period Nine) Nine.card Nine a).Nonempty) ∧
    ¬ IsCoveringSet Nine := by
  refine ⟨fun a => ?_,nine_not⟩
  obtain ⟨T,m,e,v⟩ := many a
  rw [nine_period]
  exact ⟨T,mem_groups.mpr ⟨e.ne_empty,m,card_le_card m,v⟩⟩
end
end Erdos1189.Pattern
