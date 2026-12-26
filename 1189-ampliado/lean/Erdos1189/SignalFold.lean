import Erdos1189.SignalCard
namespace Erdos1189.Indicator
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}
open Tape
variable {F G : ℕ → Index → ℚ}
open Erdos1189.Register

/-! One contraction returns a sum over all permission words. Products
of site weights can further condition the sum on prescribed letters. -/

def contract (u : List ℕ) (M : Readout) : ℚ :=
  score (Register.fold M (fun _ (_ : ℕ) => range 2) (fun _ _ z => z)) u (fun _ => 0)

def sumAt (u : List ℕ) (j : ℕ) (M : Readout) (w : ℕ → ℕ → ℚ) : ℚ :=
  contract u (times (grade u (fun t => if t = j then 1 else 0)) (times M (mono 1 w)))

theorem two_words (d : u.Nodup) :
    opts (fun _ => range 2) u = u.toFinset.powerset.image stepAll := by
  ext e
  rw [mem_image]
  change e ∈ boxAt u 1 ↔ _
  rw [mem_boxAt d]
  constructor
  · rintro ⟨s,t⟩
    refine ⟨_,mem_powerset.mpr s,?_⟩
    ext i
    simp only [stepAll_at,Finsupp.mem_support_iff]
    have := t i
    split <;> omega
  rintro ⟨S,h,rfl⟩
  rw [stepAll_set]
  refine ⟨mem_powerset.mp h,fun i => ?_⟩
  rw [stepAll_at]
  split <;> decide

theorem contract_sum (d : u.Nodup) (M : Readout) :
    contract u M = ∑ S ∈ u.toFinset.powerset, score M u (bits S) := by
  rw [contract,fold_score _ _ _ _ d,two_words d,sum_image]
  · apply sum_congr rfl
    intro S _
    apply score_ext
    exact fun i _ => stepAll_at S i
  intro S _ T _ eq
  exact (stepAll_set S).symm.trans ((congrArg Finsupp.support eq).trans (stepAll_set T))

theorem at_degree (d : u.Nodup) (j : ℕ) (M : Readout) (w : ℕ → ℕ → ℚ) :
    sumAt u j M w = ∑ S ∈ u.toFinset.powersetCard j,
      score M u (bits S) * ∏ i ∈ u.toFinset, w i (bits S i) := by
  have eq : u.toFinset.powersetCard j =
      u.toFinset.powerset.filter (fun S => S.card = j) := by
    ext
    simp [mem_powersetCard]
  rw [sumAt,contract_sum d,eq,sum_filter]
  apply sum_congr rfl
  intro S m
  rw [times_score,grade_score d (mem_powerset.mp m),times_score,mono_score d]
  split <;> simp

theorem distribution (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    {Z : Bundle} {H : Readout} (p : verified u k r Z H) (t : j ≤ k) (w : ℕ → ℕ → ℚ) :
    sumAt u j (reveal u k Z H) w =
      ∑ S ∈ (u.toFinset.powersetCard j).filter IsIrreducibleCoveringSet,
        ∏ i ∈ u.toFinset, w i (bits S i) := by
  rw [at_degree d,sum_filter]
  apply sum_congr rfl
  intro S m
  obtain ⟨s,h⟩ := mem_powersetCard.mp m
  rw [exact d v s (h.le.trans t) p]
  split <;> simp

end
end Erdos1189.Indicator
