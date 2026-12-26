import Erdos1189.TapeExact
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}
open Erdos1189.Register

/-! Bounds on state spaces before any linear compression. -/

variable {α : Type}

theorem screen_width (b : ℕ → α → Prop) : width (allOf K b) = 2 := Fintype.card_bool

theorem gate_width (k x n : ℕ) (A : Mask) : width (gate k x n A) = 12*(n+1) := by
  rw [gate,(widths _ _).2,(widths _ _).1,(widths _ _).2,(widths _ _).2,
    escapes,(widths _ _).1]
  have z (P : Decorated k) : width (minus P) = width P := rfl
  simp only [confined,howMany,used,z,screen_width,count_width]
  omega

theorem present_width (k : ℕ) (u : List ℕ) (f : 0 < i) :
    width (presentAt k u i) = 2 * i := by
  have : NeZero i := ⟨f.ne'⟩
  rw [presentAt,(widths _ _).2,used,screen_width,sameClass,dite_eq_left f]
  exact congrArg (2 * ·) (remainder_width _ _ _)

theorem tally_width (d : u.Nodup) (l : u.toFinset = stock k x) :
    width (tally k u) ≤ 2 * u.length * x := by
  rw [tally,total_width _ d]
  calc
    _ ≤ ∑ _ ∈ u.toFinset, 2*x := by
      apply sum_le_sum
      intro i m
      have g := mem_Icc.mp (mem_filter.mp (show i ∈ stock k x from l ▸ m)).1
      rw [present_width k u (show 0 < i by omega)]
      exact Nat.mul_le_mul_left _ g.2
    _ = _ := by rw [sum_const,smul_eq_mul,List.toFinset_card_of_nodup d]; ring

theorem outlier_width (l : u.toFinset = stock k x) :
    width (outlier k u) ≤ k*x := by
  let V := (period u.toFinset).primeFactors
  have c : V ⊆ Icc 2 k := fun _ m => (small_components l m).1
  have b := card_le_card c
  rw [Nat.card_Icc] at b
  unfold outlier
  rw [total_width _ (sort_nodup _ _),sort_toFinset]
  calc
    _ ≤ ∑ _ ∈ V, x := by
      apply sum_le_sum
      intro p m
      obtain ⟨_,f,g⟩ := small_components l m
      rw [detector_width f]
      exact g
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (by omega)

theorem faults_width (l : u.toFinset = stock k x) :
    width (faults k u) ≤ k*x + (u.length+1) := by
  rw [faults,(widths _ _).1,excess,count_width]
  exact Nat.add_le_add_right (outlier_width l) _

end
end Erdos1189.Tape
