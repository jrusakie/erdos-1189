import Erdos1189.ReadColumns
/-! Simultaneous accounting data for an arbitrary irreducible family. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Incidence
open Real
variable {N k n m i j r s B C h p : ℕ} {a b d : ℝ} {A H : Finset ℕ}
    {L : List (Place N)} {P Q Y : ℕ → Finset ℕ}
local instance (priority := high) (N : ℕ) : DecidableEq (Place N) := Classical.typeDecidableEq _

structure Reading (k r B C h : ℕ) (A : Finset ℕ) {N : ℕ} (L : List (Place N))
    (P Q Y : ℕ → Finset ℕ) : Prop where
  nz : N ≠ 0
  dvd : ∀ m ∈ A, m ∣ N
  card : A.card = k
  steps : Timeline (labels N) (support N) univ A r B B C h L P Q
  all : seen L L.length = univ
  alloc : Alloc (support N) univ A L P Y L.length
  twice : total (exceptions (support N) univ L P Y) L.length ≤
    2 * total (exceptions (support N) univ L P P) L.length

theorem reading_exists (p : Scales k r B B C h) (t : IsIrreducibleCoveringSet A)
    (e : A.card = k) : ∃ L : List (Place (period A)), ∃ P Q Y,
       Reading k r B C h A L P Q Y := by
  have g := (integer_iff (period_ne t.1.1) t.1.1 (fun _ m => divides_period m)).mpr t
  obtain ⟨L,P,Q,Y,u,m,z,x⟩ := charge_certificate g (active_lcm t.1.1) labels_pos p e.le
  exact ⟨_,_,_,_,period_ne t.1.1,fun _ m => divides_period m,e,u,(seen_end _).trans m,z,x⟩

variable (R : Reading k r B C h A L P Q Y)
include R

theorem Reading.batch (v : i < L.length) :
    Batch (labels N) (after L i) (Q i) r B B C h L[i] (P i) :=
  (R.steps.2.2 i v).2.1

theorem Reading.picked (v : i < L.length) : P i ⊆ A :=
  (R.batch v).1.trans (R.steps.2.2 _ v).1

theorem Reading.slots (v : i < L.length) :
    (P i).card = fee (visits (columns L) i) := by
  rw [(R.batch v).2.1,labels,card_range,fee,visits,columns_at v]
  rfl

theorem Reading.placed (v : i < L.length) (m₀ : m ∈ Y i) : m ∈ A :=
  (chosen_or_complete R.alloc v m₀).elim (fun u => R.picked v u) (fun u =>
    (member_inside.mp u).1)

theorem Reading.prior_sub : prior Y L.length ⊆ A := by
  intro m u
  obtain ⟨i,v,w⟩ := mem_prior.mp u
  exact R.placed v w

theorem Reading.prior_amount (u : i ≤ L.length) :
    (prior Y i).card = bill (visits (columns L)) i := by
  have g : capacity (labels N) (seen L i) = bill (visits (columns L)) i := by
    induction i with
    | zero => simp [seen,capacity,bill]
    | succ i ih =>
      rw [cap_step R.steps u,R.slots u,step_bill,ih (by omega),add_comm]
  exact (alloc_cost R.steps u (fun _ x => R.alloc _ (x.trans_le u))).trans g

theorem Reading.route : Route k (columns L) L.length := by
  refine ⟨fun i u => ?_,?_⟩
  · rw [columns_at u]
    exact base_prime _
  · rw [←R.prior_amount le_rfl,←R.card]
    exact card_le_card R.prior_sub

theorem Reading.read (v : i ≤ L.length) (u : m ∈ A) :
    (∏ j ∈ before L i m, columns L j) * (∏ j ∈ after L i m, base j) = m :=
  read_row R.nz (R.dvd _ u) R.steps.1 v

theorem Reading.finish (u : m ∈ A) : m ∈ bases k (columns L) L.length := by
  have e := R.read le_rfl u
  have y : after L L.length m = ∅ := by simp [after,live,R.all]
  rw [y,prod_empty,mul_one] at e
  exact e ▸ R.route.bases_mem (before_sub _ _ m)

theorem Reading.last : A \ prior Y L.length ∈ terminal k (columns L) L.length := by
  rw [terminal,mem_powersetCard,card_sdiff_of_subset R.prior_sub,R.prior_amount le_rfl,R.card]
  exact ⟨fun _ u => R.finish (mem_sdiff.mp u).1,rfl⟩

end
end Erdos1189.Refined
