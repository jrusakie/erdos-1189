import Erdos1189.Median
namespace Erdos1189.Compression
open Finset Matrix Erdos1189.Register Erdos1189.Span Erdos1189.Tape Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {α β γ : Type} {S₀ : Type} [Fintype S₀]
variable {e c b z : Index} {P : Collection} {w : Quote k} {A S T C : Mask}

/-! Plain functions of a sparse word, including functions prescribed
on the entire low-support region. -/

def layerSize (k r : ℕ) := 2 * (r+1)^(k/2)

def budget (k r n : ℕ) := 2^n * layerSize k r

theorem single (d : u.Nodup) (l : u ≠ []) (s : S ⊆ u.toFinset)
    (t : S.card ≤ k) (r : ℕ) (y : Index → K) :
    ∃ M : Machine K ℕ, width M ≤ layerSize k r ∧
      ∀ e ∈ opts (power r) u, score M u e = if e.support = S then y e else 0 := by
  have b : mass S u ≤ k/2+k/2+1 := by
    rw [measure S d,inter_eq_right.mpr s]
    omega
  obtain ⟨v,i,w,rfl,h,g⟩ := cut l b
  refine ⟨slab v i w (ribbon S r) y,?_,?_⟩
  · rw [slab_size,layerSize,two_mul]
    exact Nat.add_le_add ((count_bound ..).trans (Nat.pow_le_pow_right (by omega) h))
      ((count_bound ..).trans (Nat.pow_le_pow_right (by omega) g))
  intro e m
  rw [slab_value _ _ _ _ _ d ((power_iff d).mp m).1]
  simp only [pin d s m]

theorem empty_width (K α : Type) [Field K] : width (Register.zero K α) = 0 :=
  (Fintype.card_eq_zero : Fintype.card Empty = 0)

theorem assemble {I : Type} (T : Finset I) (M : I → Machine K α) (b : ℕ)
    (h : ∀ i ∈ T, width (M i) ≤ b) :
    ∃ D : Machine K α, width D ≤ T.card * b ∧
      ∀ a : ℕ → α, score D u a = ∑ i ∈ T, score (M i) u a := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨Register.zero K α,by rw [empty_width]; exact Nat.zero_le _,by simp [score_zero]⟩
  | @insert j T s ih =>
    obtain ⟨D,l,a⟩ := ih (fun i t => h i (mem_insert_of_mem t))
    refine ⟨plus (M j) D,?_,fun q => ?_⟩
    · rw [(widths _ _).1,card_insert_of_notMem s,Nat.succ_mul,add_comm]
      exact Nat.add_le_add l (h _ (mem_insert_self _ _))
    rw [plus_score,a,sum_insert s]

def masks (k : ℕ) (u : List ℕ) :=
  u.toFinset.powerset.filter (fun S => S.card ≤ k)

theorem fits (u : List ℕ) (k : ℕ) :
    (masks k u).card ≤ 2^u.length :=
  (card_filter_le _ _).trans (by
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (List.toFinset_card_le u))

theorem truncate (d : u.Nodup) (l : u ≠ []) (k r : ℕ) (y : Index → K) :
    ∃ M : Machine K ℕ, width M ≤ budget k r u.length ∧
      ∀ e ∈ opts (power r) u, e.support.card ≤ k → score M u e = y e := by
  have a (S : Mask) : ∃ M : Machine K ℕ, width M ≤ layerSize k r ∧
      (S ∈ masks k u → ∀ e ∈ opts (power r) u, score M u e =
        if e.support = S then y e else 0) := by
    by_cases v : S ∈ masks k u
    · obtain ⟨z,t⟩ := mem_filter.mp v
      obtain ⟨M,h,p⟩ := single d l (mem_powerset.mp z) t r y
      exact ⟨M,h,fun _ => p⟩
    exact ⟨Register.zero K ℕ,by rw [empty_width]; exact Nat.zero_le _,fun t => (v t).elim⟩
  choose M h p using a
  obtain ⟨D,b,c⟩ := assemble (u:=u) (masks k u) M _ (fun S _ => h S)
  refine ⟨D,b.trans (Nat.mul_le_mul_right _ (fits u k)),fun e m t => ?_⟩
  have j : e.support ∈ masks k u := mem_filter.mpr
    ⟨mem_powerset.mpr ((power_iff d).mp m).1,t⟩
  rw [c,sum_eq_single_of_mem _ j,p _ j e m,ite_eq_left rfl]
  intro S s y'
  rw [p _ s e m,ite_eq_right (Ne.symm y')]

end
end Erdos1189.Compression
