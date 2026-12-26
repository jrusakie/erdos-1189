import Erdos1189.SweepAnswer
/-! Read a single vector of field elements off the pivots. It certifies all exclusions. -/
namespace Erdos1189.Sweep
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

def amountDue (r : ℕ) (w : Index → R) (e : Index) := ((neighbors r e).map w).sum

def confirms (k r : ℕ) (U : Mask) (P : Collection) (w : Index → R) :=
  ∀ e ∈ ledger U k r, unblocked P e.support → amountDue r w e = target R e

def positive (U : Mask) (k : ℕ) (P : Collection) :=
  (∀ S ∈ P, S ⊆ U ∧ S.card ≤ k ∧ IsCoveringSet S) ∧
  (∀ S ∈ P, ∀ T ∈ P, ¬S ⊂ T)

theorem true_positive (g : reports U k P) : positive U k P :=
  ⟨fun S m => ⟨((g S).mp m).1,((g S).mp m).2.1,((g S).mp m).2.2.1⟩,
   fun S m T t j => ((g T).mp t).2.2.2 _ j ((g S).mp m).2.2.1⟩

theorem read_neighbors (l : Reader K) (e : Index) (r : ℕ) :
    l (vector K r e) = amountDue r (fun b => l (cell b [])) e := by
  rw [amountDue,vector,row]
  generalize neighbors _ _ = a
  induction a with
  | nil => simp [parse]
  | cons b a ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,parse,map_add,map_smul,ih]
    simp

theorem amount_map (φ : R →+* K) (e : Index) (r : ℕ) (w : Index → R) :
    φ (amountDue r w e) = amountDue r (fun b => φ (w b)) e := by
  simp [amountDue,map_list_sum,List.map_map,Function.comp_def]

theorem target_map (φ : R →+* K) (e : Index) : φ (target R e) = target K e := by
  simp [target,apply_ite φ]

noncomputable def price (w : Index → K) : Reader K :=
  Finsupp.linearCombination K (fun t : Index × List Unit => w t.1)

theorem price_cell (w : Index → K) (b : Index) : price w (cell b []) = w b := by
  simp [price,cell]

theorem printed_obstruction (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (φ : R →+* K) {w : Index → R} (b : confirms k r U P w)
    (s : S ⊆ U) (t : S.card ≤ k) (p : IsCoveringSet S) :
    ∃ T ∈ P, T ⊆ S := by
  by_contra! h
  apply no_origin_reader η v s p t r (price (fun i => φ (w i)))
  intro e m l
  have g := b e m (fun A a f => h A a (f.trans l))
  rw [read_neighbors]
  simp only [price_cell,←amount_map,g,target_map]
  rfl

theorem independent_check (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (φ : R →+* K) {w : Index → R} (b : confirms k r U P w)
    (q : positive U k P) : reports U k P := by
  intro S
  constructor
  · intro j
    obtain ⟨a,t,c⟩ := q.1 _ j
    refine ⟨a,t,c,fun A h g => ?_⟩
    obtain ⟨T,m,l⟩ := printed_obstruction η v φ b (h.1.trans a)
      ((card_le_card h.1).trans t) g
    exact q.2 _ m _ j ⟨l.trans h.1,fun u => h.2 (u.trans l)⟩
  rintro ⟨s,t,p⟩
  obtain ⟨T,m,l⟩ := printed_obstruction η v φ b s t p.1
  have h : S ⊆ T := Classical.byContradiction fun g => p.2 _ ⟨l,g⟩ (q.1 _ m).2.2
  rwa [Subset.antisymm h l]

end Erdos1189.Sweep
