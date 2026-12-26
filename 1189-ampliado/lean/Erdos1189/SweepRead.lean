import Erdos1189.SweepSchedule
/-! Evaluating a prefix. A positive check for each emission is sufficient at any depth. -/
namespace Erdos1189.Sweep
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

open Transport Transport.Direct

def emitted (P : Collection) (j : ℕ) := P.filter (fun S => S.card = j)

theorem degrees (w : reports (stock k x) k P) (t : j ≤ k) :
    S ∈ emitted P j ↔ IsIrreducibleCoveringSet S ∧ S.card = j ∧ height S ≤ x := by
  rw [emitted,mem_filter,w]
  constructor
  · rintro ⟨⟨q,_,h⟩,e⟩
    exact ⟨h,e,height_le fun _ s => (mem_Icc.mp (mem_filter.mp (q s)).1).2⟩
  rintro ⟨h,e,y⟩
  have b := e.le.trans t
  exact ⟨⟨present h b (fun _ m => (below_height m).trans y),b,h⟩,e⟩

theorem spectrum (w : reports (stock k x) k P) (t : j ≤ k) :
    i ∈ (emitted P j).image height ↔ i ∈ largestModulus j ∧ i ≤ x := by
  constructor
  · intro l
    obtain ⟨A,m,rfl⟩ := mem_image.mp l
    obtain ⟨h,q,s⟩ := (degrees w t).mp m
    exact ⟨⟨A,h,q,at_height h.1.nonempty⟩,s⟩
  rintro ⟨⟨A,h,q,y⟩,s⟩
  have e := (at_height h.1.nonempty).unique y
  exact mem_image.mpr ⟨A,(degrees w t).mpr ⟨h,q,e.le.trans s⟩,e⟩

def takeBest (k : ℕ) (P : Collection) :=
  let Z := firsts (emitted P k)
  if l : Z.Nonempty then some (readOne Z l) else none

def optimal (k : ℕ) (S : Mask) :=
  IsIrreducibleCoveringSet S ∧ S.card = k ∧ IsLeast (largestModulus k) (height S)

theorem read_least (w : reports (stock k x) k P) (h : takeBest k P = some S) :
    optimal k S ∧ height S ≤ x := by
  unfold takeBest at h
  dsimp only at h
  split at h
  next v =>
    obtain rfl := Option.some.inj h
    obtain ⟨q,y⟩ := mem_filter.mp (readOne_info v).1
    obtain ⟨a,b,c⟩ := (degrees w le_rfl).mp q
    refine ⟨⟨a,b,⟨_,a,b,at_height a.1.nonempty⟩,fun i t => ?_⟩,c⟩
    rcases le_total i x with l|l
    · obtain ⟨A,m,rfl⟩ := mem_image.mp ((spectrum w le_rfl).mpr ⟨t,l⟩)
      exact y A m
    exact c.trans l
  contradiction

theorem read_none (w : reports (stock k x) k P) (h : takeBest k P = none)
    (a : i ∈ largestModulus k) : x < i := by
  by_contra! l
  obtain ⟨A,q,_⟩ := mem_image.mp ((spectrum w le_rfl).mpr ⟨a,l⟩)
  have v := firsts_full (show (emitted P k).Nonempty from ⟨A,q⟩)
  rw [takeBest,dite_eq_left v] at h
  contradiction

theorem early_optimum (w : ∀ S ∈ (throughHeight k r x).1, IsCoveringSet S) :
    (∀ S, takeBest k (throughHeight k r x).1 = some S → optimal k S) ∧
    (takeBest k (throughHeight k r x).1 = none → ∀ i ∈ largestModulus k, x < i) := by
  have h := validated k r x w
  exact ⟨fun _ a => (read_least h a).1,fun v _ => read_none h v⟩

end Erdos1189.Sweep
