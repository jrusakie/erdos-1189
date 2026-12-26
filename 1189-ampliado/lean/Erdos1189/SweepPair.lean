import Erdos1189.SweepLoss
/-! Pairing with a genuine placement gives an obstruction to interpolation at every depth. -/
namespace Erdos1189.Sweep
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

noncomputable section
open scoped Classical

def ledger (U : Mask) (k r : ℕ) :=
  ((box k (r+1) (U.sort (· ≤ ·))).filter
    (fun e => decide (period U ∣ load (period U) e))).toFinset

theorem entry_iff : e ∈ ledger U k r ↔ On U k r (period U) e := by
  simp only [ledger,List.mem_toFinset,List.mem_filter,mem_box (sort_nodup _ _),
    sort_toFinset,mem_sort,decide_eq_true_eq,On,and_assoc]

theorem origin_mem (U : Mask) (k r : ℕ) : 0 ∈ ledger U k r :=
  entry_iff.mpr (by simp [On,Valid,load_zero])

theorem sum_entries (l : Chain K Z →ₗ[K] K) (m : ∀ t ∈ C, t.1 ∈ H) :
    ∑ e ∈ H, parse K Z C (e,[]) * l (cell e []) = l (parse K Z C) := by
  induction C with
  | nil => simp [parse]
  | cons a C ih =>
    rcases a with ⟨b,t⟩
    have q : b ∈ H := m _ List.mem_cons_self
    simp only [parse,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,
      map_add,map_smul,ih (fun t m' => m t (List.mem_cons_of_mem _ m'))]
    congr 1
    rw [sum_eq_single_of_mem b q]
    · simp [cell]
    intro i _ z
    simp [cell,z]

theorem winning_relation (K : Type) [Field K] (d : u.Nodup) (a : u.toFinset = U)
    (l : Form K (period U)) (h : ZeroOn (period U) k r u l) :
    ∑ e ∈ ledger U k r, l (cell e []) • vector K r e = 0 := by
  apply Finsupp.ext
  rintro ⟨b,y⟩
  rw [Finsupp.finsetSum_apply,Finsupp.zero_apply]
  by_cases z : y = []
  · subst y
    have t : ∀ e ∈ ledger U k r, On u.toFinset k r (period U) e :=
      fun e m => by rw [a]; exact entry_iff.mp m
    by_cases v : b ∈ box k r u
    · have p : ∀ j ∈ balance (period U) (vertices k b u), j.1 ∈ ledger U k r := by
        rintro ⟨c,s⟩ m
        exact entry_iff.mpr (a ▸ (in_cube d v m).1)
      refine Eq.trans ?_ ((sum_entries l p).trans (h b v))
      apply sum_congr rfl
      intro c m
      rw [Finsupp.smul_apply,smul_eq_mul,mul_comm,transpose K _ d (t _ m) v]
    apply sum_eq_zero
    intro e m
    have q : ¬ shape r e b := fun g => v (shape_in d (t e m) g)
    rw [Finsupp.smul_apply,vector_at,ite_eq_right q,smul_zero]
  apply sum_eq_zero
  intro e m
  rw [Finsupp.smul_apply,vector_nil _ _ _ _ _ z,smul_zero]

theorem no_origin_reader (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (s : S ⊆ U) (w : IsCoveringSet S) (t : S.card ≤ k) (r : ℕ)
    (l : Reader K) (q : ∀ e ∈ ledger U k r, e.support ⊆ S →
        l (vector K r e) = if e = 0 then 1 else 0) : False := by
  let u := U.sort (· ≤ ·)
  have f : u.Nodup := sort_nodup _ _
  have g : u.toFinset = U := sort_toFinset _ _
  obtain ⟨c,b,a⟩ := placement_rows η v g.subset f (s.trans g.symm.subset) w t r
  have y := congrArg l (winning_relation K f g c b)
  rw [map_sum,map_zero,sum_eq_single_of_mem 0 (origin_mem U k r)] at y
  · rw [map_smul,q 0 (origin_mem ..) (by simp),ite_eq_left rfl,smul_eq_mul,mul_one] at y
    exact (a 0).mpr (by simp) y
  intro e i j
  rw [map_smul]
  by_cases m : e.support ⊆ S
  · rw [q e i m,ite_eq_right j,smul_zero]
  have z : c (cell e []) = 0 := Classical.byContradiction (fun h => m ((a e).mp h))
  rw [z,zero_smul]

end

end Erdos1189.Sweep
