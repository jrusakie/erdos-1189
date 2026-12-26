import Erdos1189.SearchSignal
namespace Erdos1189.Search
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t M : List Index} {H : Finset Index} {P : Collection}

/-! Possible forbidden sets are retained only until they become impossible.
The integer load suffices even when many labels have already been read. -/

def grade (P : Collection) (L : ℕ) (D : Mask) (e : Index) :=
  (e.support.card,load L e % L,P.filter (fun T => T ∩ D ⊆ e.support))

variable {y : Index}

theorem partitioned (s : e.support ⊆ D) (t : Disjoint y.support D) :
    T ⊆ (e+y).support ↔ T ∩ D ⊆ e.support ∧ T \ D ⊆ y.support := by
  rw [plus_support]
  constructor
  · intro j
    constructor
    · intro i m
      obtain ⟨p,h⟩ := mem_inter.mp m
      exact (mem_union.mp (j p)).resolve_right fun q => disjoint_left.mp t q h
    intro i m
    obtain ⟨p,h⟩ := mem_sdiff.mp m
    exact (mem_union.mp (j p)).resolve_left fun q => h (s q)
  rintro ⟨h,g⟩ i m
  by_cases q : i ∈ D
  · exact mem_union_left _ (h (mem_inter.mpr ⟨m,q⟩))
  exact mem_union_right _ (g (mem_sdiff.mpr ⟨m,q⟩))

theorem fresh (s : e.support ⊆ D) (t : Disjoint y.support D) (L : ℕ) :
    unblocked P (e+y).support ↔ ∀ T ∈ (grade P L D e).2.2, ¬ T \ D ⊆ y.support := by
  simp only [unblocked,partitioned s t,grade,mem_filter]
  exact ⟨fun f _ g h => f _ g.1 ⟨g.2,h⟩,fun f _ g h => f _ ⟨g,h.1⟩ h.2⟩

def eligible (P : Collection) (L k : ℕ) (e : Index) :=
  e.support.card ≤ k ∧ L ∣ load L e ∧ unblocked P e.support

instance (P : Collection) (L k : ℕ) (e : Index) : Decidable (eligible P L k e) := by
  unfold eligible; infer_instance

theorem same (s : e.support ⊆ D) (w : b.support ⊆ D) (t : Disjoint y.support D)
    (q : grade P L D b = grade P L D e) (h : eligible P L k (e+y)) :
    eligible P L k (b+y) ∧ (b+y).support.card = (e+y).support.card := by
  have a : (b+y).support.card = (e+y).support.card := by
    rw [plus_support,plus_support,card_union_of_disjoint (t.symm.mono_left w),
      card_union_of_disjoint (t.symm.mono_left s)]
    exact congrArg (· + y.support.card) (congrArg Prod.fst q)
  refine ⟨⟨a.le.trans h.1,?_,?_⟩,a⟩
  · have g : load L b % L = load L e % L := congrArg (fun z => z.2.1) q
    have j := Nat.dvd_iff_mod_eq_zero.mp h.2.1
    rw [load_add,Nat.add_mod] at j
    rwa [Nat.dvd_iff_mod_eq_zero,load_add,Nat.add_mod,g]
  rw [fresh w t L,q,←fresh s t L]
  exact h.2.2

end Erdos1189.Search
