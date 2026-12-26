import Erdos1189.SignalWindows
namespace Erdos1189.Indicator
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}
open Tape

/-! Replace the congruence by a short list of ordinary equalities.
The list has polynomial length even when the period is large. -/

theorem forward_iff (d : u.Nodup) (s : S ⊆ u.toFinset)
    (h : ∀ e ∈ boxAt u (r+1), e ∉ ledger S k r → g e = 0) :
    (∀ b ∈ boxAt u r, ∑ e ∈ after u b, g e = 0) ↔ relation S k r g := by
  constructor
  · intro l
    apply Finsupp.ext
    rintro ⟨b,y⟩
    rw [Finsupp.finsetSum_apply,Finsupp.zero_apply]
    by_cases q : y = []
    · subst y
      by_cases m : b ∈ boxAt u r
      · simpa only [Finsupp.smul_apply,smul_eq_mul] using (after_sum d s h m).symm.trans (l _ m)
      apply sum_eq_zero
      intro e t
      have n : ¬ shape r e b := fun p => m (fits d s t p)
      rw [Finsupp.smul_apply,vector_at,ite_eq_right n,smul_zero]
    apply sum_eq_zero
    intro e _
    rw [Finsupp.smul_apply,vector_nil _ _ _ _ _ q,smul_zero]
  intro f b m
  rw [after_sum d s h m]
  have z := congrArg (fun x : Chain ℚ Unit => x (b,[])) f
  simpa only [Finsupp.finsetSum_apply,Finsupp.smul_apply,Finsupp.zero_apply,smul_eq_mul] using z

def levels (k r : ℕ) := range (k*(r+1)+1)

def error (U : Mask) (j : ℕ) (e : Index) : ℚ :=
  (load (period U) e : ℚ) - (j * period U : ℕ)

theorem load_bound (d : u.Nodup) (b : e ∈ boxAt u (r+1)) (h : e.support.card ≤ k) :
    load L e ≤ k*(r+1)*L := by
  calc
    _ ≤ ∑ _i ∈ e.support, (r+1)*L :=
      sum_le_sum fun i _ => Nat.mul_le_mul (((mem_boxAt d).mp b).2 i) (Nat.div_le_self _ _)
    _ = e.support.card*((r+1)*L) := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := by rw [mul_assoc k]; exact Nat.mul_le_mul_right _ h

theorem error_zero : error U j e = 0 ↔ load (period U) e = j*period U := by
  rw [error,sub_eq_zero,Nat.cast_inj]

theorem index_iff (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (s : S ⊆ u.toFinset) (t : S.card ≤ k) (b : e ∈ boxAt u (r+1)) :
    e ∈ ledger S k r ↔ e.support ⊆ S ∧ ∃ j ∈ levels k r, error u.toFinset j e = 0 := by
  rw [old_iff s v,entry_iff]
  constructor
  · rintro ⟨⟨⟨_,h⟩,_,g⟩,m⟩
    obtain ⟨j,y⟩ := g
    rw [mul_comm] at y
    have q := load_bound (L:=period u.toFinset) d b h
    rw [y] at q
    exact ⟨m,j,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_right q
      (Nat.pos_of_ne_zero (period_ne v)))),error_zero.mpr y⟩
  rintro ⟨m,j,_,g⟩
  exact ⟨⟨⟨m.trans s,(card_le_card m).trans t⟩,fun i _ => ((mem_boxAt d).mp b).2 i,
    ⟨j,(error_zero.mp g).trans (mul_comm ..)⟩⟩,m⟩

end
end Erdos1189.Indicator
