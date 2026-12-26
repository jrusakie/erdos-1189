import Erdos1189.SweepFinish
/-! As labels become available, old rows survive exactly. -/
namespace Erdos1189.Sweep
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

theorem scale_test (s : e.support ⊆ U) (t : U ⊆ D) (v : ∀ i ∈ D, 1 < i) :
    period U ∣ load (period U) e ↔ period D ∣ load (period D) e := by
  have g : period U ∣ period D := lcm_dvd (fun _ m => divides_period (t m))
  obtain ⟨c,h⟩ := g
  have p := period_ne v
  have q : 0 < c := Nat.pos_of_ne_zero (fun z => p (by rw [h,z,mul_zero]))
  have w : load (period D) e = c * load (period U) e := by
    unfold load Finsupp.sum
    rw [mul_sum]
    refine sum_congr rfl fun i m => ?_
    have u := divides_period (s m)
    dsimp only
    rw [h,mul_comm (period U),Nat.mul_div_assoc _ u,mul_left_comm]
  rw [w,h,mul_comm (period U)]
  exact ⟨Nat.mul_dvd_mul_left _,Nat.dvd_of_mul_dvd_mul_left q⟩

theorem old_iff (t : U ⊆ D) (v : ∀ i ∈ D, 1 < i) :
    e ∈ ledger U k r ↔ e ∈ ledger D k r ∧ e.support ⊆ U := by
  rw [entry_iff,entry_iff]
  constructor
  · rintro ⟨⟨a,c⟩,f,b⟩
    refine ⟨⟨⟨a.trans t,c⟩,fun i _ => ?_,(scale_test a t v).mp b⟩,a⟩
    by_cases q : i ∈ e.support
    · exact f i (a q)
    exact (Finsupp.notMem_support_iff.mp q).le.trans (Nat.zero_le _)
  rintro ⟨⟨w,f,b⟩,a⟩
  exact ⟨⟨a,w.2⟩,fun i m => f i (t m),(scale_test a t v).mpr b⟩

def register (U : Mask) (k r : ℕ) :=
  ((box k (r+1) (U.sort (· ≤ ·))).filter
    (fun e => decide (period U ∣ load (period U) e))).dedup

theorem register_iff : e ∈ register U k r ↔ e ∈ ledger U k r := by
  rw [register,ledger,List.mem_toFinset,List.mem_dedup]

def order (a : List Index) :=
  a.mergeSort (fun c e => decide (c.support.card ≤ e.support.card))

theorem suitable (n : a.Nodup) : (order a).Pairwise before := by
  have d : (order a).Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr n
  have g := List.pairwise_mergeSort
    (le:=fun c e : Index => decide (c.support.card ≤ e.support.card))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ a b => a.trans b)
    (by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => le_total _ _) a
  apply List.pairwise_iff_getElem.mpr
  intro i j h l t
  have r := List.pairwise_iff_getElem.mp (show (order a).Pairwise (· ≠ ·) from d) i j h l t
  have p := of_decide_eq_true (List.pairwise_iff_getElem.mp g i j h l t)
  exact ⟨r,fun z => (not_lt_of_ge p) (card_lt_card z)⟩

def more (U D : Mask) (k r : ℕ) :=
  order ((register D k r).filter (fun e => decide (¬e.support ⊆ U)))

theorem more_iff : e ∈ more U D k r ↔ e ∈ ledger D k r ∧ ¬e.support ⊆ U := by
  rw [more,order,List.mem_mergeSort,List.mem_filter,decide_eq_true_eq,register_iff]

theorem fresh_order (U D : Mask) (k r : ℕ) : (more U D k r).Pairwise before :=
  suitable (List.Nodup.filter _ (List.nodup_dedup _))

end Erdos1189.Sweep
