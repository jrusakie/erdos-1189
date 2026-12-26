import Erdos1189.FibreSpace
/-! Genuine placements, taking the zero extension outside the support exactly once. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}

open Grid Phase
variable {L : ℕ} {ξ : K} {f g : Choice}


structure Placed (L k : ℕ) (U S : Mask) (f : Choice) : Prop where
  inside : S ⊆ U
  size : S.card = k
  regular : Regular S f
  off : ∀ i ∉ S, f i = 0
  covers : Solves (range L) S f

abbrev Placement (L k : ℕ) (U : Mask) :=
  {p : Mask × Choice // Placed L k U p.1 p.2}

def initial (k : ℕ) (U : Mask) := ∀ S ⊆ U, IsCoveringSet S → k ≤ S.card

theorem first_iff (v : ∀ i ∈ U, 1 < i) (h : IsPrimitiveRoot ξ (period U)) :
    First (Phase.marks (period U) ξ) k U ↔ initial k U := by
  have b (j : ℕ) := encoded (k:=j) (Nat.pos_of_ne_zero (period_ne v)) h (fun _ m => divides_period m)
  constructor
  · intro l S g w
    have r : ∃ T ⊆ U, T.card ≤ S.card ∧ Possible (range (period U)) T :=
      ⟨S,g,le_rfl,(period_iff v g).mpr w⟩
    obtain ⟨T,q,t,a,e⟩ := (b _).mpr r
    exact (l _ q a e).trans t
  intro l S g a e
  have r : Hittable (Phase.marks (period U) ξ) S.card U := ⟨S,g,le_rfl,a,e⟩
  obtain ⟨T,q,t,w⟩ := (b _).mp r
  exact (l _ q ((period_iff v q).mp w)).trans t

def glyph (L : ℕ) (ξ : K) (S : Mask) (f : Choice) (i : ℕ) :=
  if i ∈ S then letter L ξ (f i) i else 0

def writePoint (v : ∀ i ∈ U, i ∣ L) (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    (q : Placement L k U) : Point (Phase.marks L ξ) k U := by
  refine ⟨(q.val.1,glyph L ξ q.val.1 q.val.2),q.property.inside,q.property.size,?_,?_,?_⟩
  · intro i m
    change glyph _ _ _ _ _ ≠ 0
    rw [glyph,ite_eq_left m]
    exact (letter_ne (L:=L) (z:=q.val.2 i) (i:=i) (h.ne_zero p.ne'))
  · intro i m
    exact ite_eq_right m
  intro z
  obtain ⟨i,m,e⟩ := q.property.covers z.val z.property
  refine ⟨i,m,?_⟩
  change glyph _ _ _ _ _ = letter L ξ _ _
  rw [glyph,ite_eq_left m,←e,letter_mod h p (v i (q.property.inside m))]

theorem write_inj (v : ∀ i ∈ U, i ∣ L) (p : 0 < L) (h : IsPrimitiveRoot ξ L) :
    Function.Injective (writePoint (k:=k) v p h) := by
  rintro ⟨⟨A,f⟩,x⟩ ⟨⟨B,g⟩,y⟩ e
  obtain ⟨rfl,z⟩ : A = B ∧ glyph L ξ A f = glyph L ξ B g :=
    Prod.mk.inj (congrArg Subtype.val e)
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change f = g
  funext i
  by_cases m : i ∈ A
  · have u := congrFun z i
    rw [glyph,glyph,ite_eq_left m,ite_eq_left m] at u
    exact letter_inj h p (v _ (x.inside m)) (x.regular _ m) (y.regular _ m) u
  exact (x.off _ m).trans (y.off _ m).symm


theorem write_surj (v : ∀ i ∈ U, i ∣ L) (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    (b : First (Phase.marks L ξ) k U) :
    Function.Surjective (writePoint (k:=k) v p h) := by
  rintro ⟨⟨A,t⟩,q⟩
  change Fits _ _ _ A t at q
  choose z e _ using fun i m => private_hit b q (i:=i) m
  let f : Choice := fun i => if m : i ∈ A then (z i m).val % i else 0
  have g : Regular A f := by
    intro i m
    rw [show f i = _ from dite_eq_left m]
    exact Nat.mod_lt _ (Nat.pos_of_dvd_of_pos (v _ (q.inside m)) p)
  have w (i : ℕ) (m : i ∈ A) : t i = letter L ξ (f i) i := by
    rw [show f i = _ from dite_eq_left m,letter_mod h p (v _ (q.inside m))]
    exact e i m
  have o : ∀ i ∉ A, f i = 0 := fun _ n => dite_eq_right n
  have r : Solves (range L) A f := by
    intro x m
    obtain ⟨i,u,l⟩ := q.hits ⟨x,m⟩
    have d := v i (q.inside u)
    exact ⟨i,u,letter_inj h p d (Nat.mod_lt _ (Nat.pos_of_dvd_of_pos d p)) (g i u)
      ((letter_mod h p d).trans (l.symm.trans (w i u)))⟩
  refine ⟨⟨(A,f),q.inside,q.size,g,o,r⟩,Subtype.ext ?_⟩
  change (A,glyph L ξ A f) = (A,t)
  congr 1
  funext i
  by_cases m : i ∈ A
  · rw [glyph,ite_eq_left m,w i m]
  rw [glyph,ite_eq_right m,q.off _ m]

end
end Erdos1189.Fibre
