import Erdos1189.RegisterTable
namespace Erdos1189.Register
open Finset Matrix
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {α β γ : Type} {S₀ : Type} [Fintype S₀]

/-! Finite-state arithmetic for linear forms and bounded counters. -/

variable (p : ℕ) [NeZero p] (f : ℕ → α → ZMod p) (g : ZMod p → K)

def remainder : Machine K α :=
  walk (0 : ZMod p) (fun i a s => s + f i a) g

omit [NeZero p] in
theorem path_sum (d : u.Nodup) (a : ℕ → α) (s : ZMod p) :
    path (fun i x t => t + f i x) a u s = s + ∑ i ∈ u.toFinset, f i (a i) := by
  induction u generalizing s with
  | nil => simp [path]
  | cons i u ih =>
    obtain ⟨q,y⟩ := List.nodup_cons.mp d
    rw [path,ih y,List.toFinset_cons,sum_insert (by simpa using q),add_assoc]

theorem remainder_score (a : ℕ → α) (d : u.Nodup) :
    score (remainder p f g) u a = g (∑ i ∈ u.toFinset, f i (a i)) := by
  rw [remainder,walk_score,path_sum p f d,zero_add]

theorem remainder_width : width (remainder p f g) = p := ZMod.card p

variable (b : ℕ → α → Prop) (l : ℕ) (y : ℕ → K)

def count : Machine K α :=
  remainder (l+1) (fun i a => if b i a then 1 else 0) (fun t => y t.val)

theorem count_score (d : u.Nodup) (a : ℕ → α) :
    score (count b u.length y) u a = y (u.toFinset.filter (fun i => b i (a i))).card := by
  rw [count,remainder_score _ _ _ a d]
  have v : (u.toFinset.filter (fun i => b i (a i))).card < u.length+1 :=
    Nat.lt_succ_of_le ((card_filter_le _ _).trans (List.toFinset_card_le _))
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,ZMod.val_natCast,Nat.mod_eq_of_lt v]

theorem count_width : width (count b l y) = l+1 := remainder_width _ _ _

end
end Erdos1189.Register
