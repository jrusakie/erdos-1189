import Erdos1189.GlobalRun
namespace Erdos1189.Global
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep Erdos1189.Adaptive
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open Transport Transport.Direct
variable {y : ℕ} {w : Index → FieldAt k} {F : Collection}

/-! A single depth suffices for every subpool and every restriction
specified by forbidden supports. No lower bound on the depth is used in
the forward implication from a genuine cover to an incompatibility. -/

def adequate (k x r : ℕ) := ∃ P w, record k x r P w

def opportunity (k : ℕ) (P : Collection) (S : Mask) :=
  S.card ≤ k ∧ unblocked P S ∧ IsCoveringSet S

def conflict (k r : ℕ) (P : Collection) (D : Mask) :=
  clash (FieldAt k) D k r P = true

instance (k r : ℕ) (P : Collection) (D : Mask) : Decidable (conflict k r P D) := by
  unfold conflict; infer_instance

theorem enough (k x : ℕ) : adequate k x (k+1) :=
  ⟨_,_,true_positive (Cross.full k x),Cross.sparse k (k+1) x⟩

theorem restrict (s : U ⊆ D) (v : ∀ i ∈ D, 1 < i)
    (q : confirms k r D P w) : confirms k r U P w :=
  fun _ m => q _ ((old_iff s v).mp m).1

theorem larger (s : U ⊆ D) (v : ∀ i ∈ D, 1 < i)
    (q : conflict k r P U) : conflict k r P D := by
  rw [conflict,alternative] at q ⊢
  exact fun ⟨w,h⟩ => q ⟨w,restrict s v h⟩

theorem forces (s : D ⊆ Sweep.stock k x) (t : S ⊆ D) (g : opportunity k P S) (r : ℕ) :
    conflict k r P D := by
  rw [conflict,alternative]
  rintro ⟨w,a⟩
  let R := FieldAt k
  let _ : NeZero (period (Sweep.stock k x) : R) := ⟨permitted k x⟩
  obtain ⟨ξ,η⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure R)
    (period (Sweep.stock k x))
  let φ := algebraMap R (AlgebraicClosure R)
  apply no_origin_reader η (proper _ _) (t.trans s) g.2.2 g.1 r (price (fun i => φ (w i)))
  intro e m l
  have b := a e ((old_iff s (proper _ _)).mpr ⟨m,l.trans t⟩)
    (fun T h f => g.2.1 T h (f.trans l))
  rw [read_neighbors]
  simp only [price_cell,←amount_map,b]
  exact target_map φ e

theorem oracle (d : adequate k x r) (s : D ⊆ Sweep.stock k x) :
    conflict k r P D ↔ ∃ S ⊆ D, opportunity k P S := by
  refine ⟨?_,fun ⟨_,h,g⟩ => forces s h g _⟩
  intro t
  obtain ⟨F,w,v,c⟩ := d
  rw [conflict,alternative] at t
  by_contra! h
  apply t
  refine ⟨w,fun e m z => c e ((old_iff s (proper _ _)).mp m).1 ?_⟩
  intro T a b
  exact h T (b.trans (entry_iff.mp m).1.1) ⟨(v.1 T a).2.1,
    fun Q j l => z Q j (l.trans b),(v.1 T a).2.2⟩

theorem smaller (a : adequate k x r) (q : y ≤ x) : adequate k y r := by
  have m := Cross.full k y
  have n : ¬ conflict k r (Cross.logAt k (k+1) y).2.1 (Sweep.stock k y) := by
    rw [oracle a (growth k q)]
    rintro ⟨S,t,v,p,g⟩
    obtain ⟨A,b,h⟩ := reduce_to_irreducible g
    exact p A ((m _).mpr ⟨b.trans t,(card_le_card b).trans v,h⟩) b
  rw [conflict,alternative,not_not] at n
  exact ⟨_,_,true_positive m,n.choose_spec⟩

end Erdos1189.Global
