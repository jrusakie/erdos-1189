import Erdos1189.SweepInvariant
/-! Correctness of the update and the strict inclusion order. -/
namespace Erdos1189.Sweep
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

variable [DecidableEq R] {F : List (Raw R)} {B : Raw R} {φ : R →+* K}
variable {s : State R}

def before (e b : Index) := e ≠ b ∧ ¬b.support ⊂ e.support

def packet (φ : R →+* K) (U : Mask) (k r : ℕ) (H : Finset Index) (s : State R) :=
  stable φ r H s ∧ H ⊆ ledger U k r ∧
  (∀ S ∈ s.1, (∃ b ∈ H, b.support = S) ∧ (r = k+1 → IsCoveringSet S)) ∧
  (∀ S ∈ s.1, ∀ T ∈ s.1, ¬ S ⊂ T)

theorem packet_empty (φ : R →+* K) (U : Mask) (k r : ℕ) :
    packet φ U k r ∅ (start R) :=
  ⟨fresh φ r, empty_subset _,by simp [start],by simp [start]⟩

theorem on_rows (m : e ∈ ledger U k (k+1)) : e ∈ rows U k :=
  mem_rows.mpr (entry_iff.mp m)

theorem emit (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (j : packet φ U k (k+1) H s) (h : e ∈ ledger U k (k+1))
    (p : ∀ c ∈ H, before c e) (q : locate (testRow (k+1) (bare s.2) e) = none) :
    IsCoveringSet e.support := by
  by_contra x
  obtain ⟨l,a,g⟩ := pivot_if_loss η v (on_rows h) x
  have t := j.1.1 l (fun i m => g i (on_rows (j.2.1 m)) (p i m).1 (p i m).2)
    (vector K (k+1) e)
  rw [(test_zero φ).mp q,map_zero,a] at t
  exact zero_ne_one t

theorem visit_cases (r : ℕ) (s : State R) (e : Index) :
    (visit r s e).1 = s.1 ∨
    (visit r s e).1 = insert e.support s.1 ∧ unblocked s.1 e.support ∧
      locate (testRow r (bare s.2) e) = none := by
  by_cases q : unblocked s.1 e.support
  · by_cases z : tag r s.2 e = 0 <;> cases h : locate (testRow r (bare s.2) e) <;> simp [visit,q,h,z]
  simp [visit,q]

theorem packet_next (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (j : packet φ U k r H s) (h : e ∈ ledger U k r)
    (p : ∀ c ∈ H, before c e) :
    packet φ U k r (insert e H) (visit r s e) := by
  refine ⟨stable_next j.1 _,insert_subset h j.2.1,?_⟩
  have y (S : Mask) (u : S ∈ s.1) :
      (∃ b ∈ insert e H, b.support = S) ∧ (r = k+1 → IsCoveringSet S) := by
    obtain ⟨⟨b,m,a⟩,x⟩ := j.2.2.1 _ u
    exact ⟨⟨b,mem_insert_of_mem m,a⟩,x⟩
  rcases visit_cases r s e with t|⟨t,a,b⟩
  · rw [t]
    exact ⟨y,j.2.2.2⟩
  rw [t]
  constructor
  · intro S m
    rcases mem_insert.mp m with rfl|u
    · refine ⟨⟨_,mem_insert_self ..,rfl⟩,?_⟩
      rintro rfl
      exact emit η v j h p b
    exact y _ u
  intro S m T t
  rcases mem_insert.mp m with rfl|m <;> rcases mem_insert.mp t with rfl|t
  · simp
  · obtain ⟨c,z,rfl⟩ := (j.2.2.1 _ t).1
    exact (p c z).2
  · exact fun g => a _ m g.1
  exact j.2.2.2 _ m _ t

theorem packet_scan (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (j : packet φ U k r H s) (g : a.Pairwise before)
    (h : ∀ e ∈ a, e ∈ ledger U k r) (p : ∀ c ∈ H, ∀ e ∈ a, before c e) :
    packet φ U k r (H ∪ a.toFinset) (scan r s a) := by
  induction a generalizing H s with
  | nil => simpa [scan] using j
  | cons b a ih =>
    obtain ⟨o,g⟩ := List.pairwise_cons.mp g
    have q := packet_next η v j (h b List.mem_cons_self) (fun c m => p c m b List.mem_cons_self)
    have z := ih q g (fun e m => h _ (List.mem_cons_of_mem _ m))
    rw [List.toFinset_cons,union_insert,←insert_union]
    apply z
    intro c m e t
    rcases mem_insert.mp m with rfl|m
    · exact o _ t
    exact p c m e (List.mem_cons_of_mem _ t)

end Erdos1189.Sweep
