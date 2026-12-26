import Erdos1189.Disburse
namespace Erdos1189.Compression
open Erdos1189.Phase Finset Matrix Erdos1189.Register Erdos1189.Span Erdos1189.Tape Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {α β γ : Type} {S₀ : Type} [Fintype S₀]
variable {e c b z : Index} {P : Collection} {w : Quote k} {A S T C : Mask}

/-! Plain prices may be truncated to at most k active letters.
Outside the good rows, absorb their full residual into the fault term. -/

theorem reprice (v : u.toFinset = stock k x) (d : u.Nodup) (l : u ≠ [])
    (g : record k x r P w) :
    ∃ W : Plain k, width W ≤ budget k r u.length ∧ record k x r P (quotation u W) := by
  obtain ⟨W,t,p⟩ := truncate d l k r w
  refine ⟨W,t,g.1,fun e m a => ?_⟩
  rw [←g.2 e m a]
  rw [←v] at m
  have b := entry_iff.mp m
  have z : e ∈ opts (power r) u := (power_iff d).mpr ⟨b.1.1,fun i y => b.2.1 i (List.mem_toFinset.mpr y)⟩
  unfold amountDue
  congr 1
  apply List.map_congr_left
  intro i h
  apply p i (Tape.fits d z h)
  refine (card_le_card ?_).trans b.1.2
  intro j w
  have y := Finsupp.mem_support_iff.mp w
  have := mem_neighbors.mp h j
  exact Finsupp.mem_support_iff.mpr (by omega)

variable [NeZero (period u.toFinset)]

def balancing (u : List ℕ) [NeZero (period u.toFinset)] (r : ℕ) (W : Plain k) : Plain k :=
  times (plus (atOrigin k) (minus (lifted r W))) (reclaim k (period u.toFinset) u.length)

theorem balancing_width (r : ℕ) (W : Plain k) :
    width (balancing u r W) = (2 + width W) * (period u.toFinset * (u.length+1)) := by
  rw [balancing,(widths _ _).2,(widths _ _).1,reclaim_size]
  rfl

theorem balancing_score (d : u.Nodup) (W : Plain k) (m : e ∈ opts (power r) u) :
    score (balancing u r W) u e =
      gap r (quotation u W) e / fault k u.toFinset e := by
  have s := ((power_iff d).mp m).1
  rw [balancing,times_score,plus_score,target_score _ s,minus_score,
    lifted_score u r W d s,reclaim_score _ d s,←sub_eq_add_neg,←div_eq_mul_inv]
  rfl

theorem reconcile (h : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup) (W : Plain k)
    {B : Mask → Prop} {R : Decorated k}
    (j : ∀ e ∈ opts (power r) u, Tape.response u B (quotient u R) e =
        net k r u (quotation u W) e) :
    equation u r B (quotation u W) (quotation u (balancing u r W)) (quotient u R) := by
  intro e m
  rw [j e m]
  have a : quotation u (balancing u r W) e =
      gap r (quotation u W) e / fault k u.toFinset e := balancing_score d W m
  rw [a]
  simp only [net,ledger_iff h v d,m,true_and]
  by_cases z : fault k u.toFinset e = 0
  · rw [ite_eq_left z,z,zero_mul,add_zero,gap,add_sub_cancel]
  rw [ite_eq_right z,add_zero,mul_div_cancel₀ _ z,gap,add_sub_cancel]

end
end Erdos1189.Compression
