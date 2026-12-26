import Erdos1189.BundleOrder
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R H : Finset I} {j : J} {s : ℕ}
    {P Q : Finset (Option I)}

/-! Bijection of the two entire sets of critical subfamilies. The
pool itself need not be critical, nor must the compressed rows be
distinct as sets of remaining coordinates. -/

def families (D : J → Finset ℕ) (S : I → Finset J) (U : Finset J) (A : Finset I) :=
  {B | B ⊆ A ∧ Core D S U B}

variable {V : Option I → Finset J}

theorem close_exact (n : R.Nonempty)
    (e : ∀ B ⊆ A, Win D S U B ↔ Win D V W (pack R B))
    (h : B ∈ families D S U A) :
    pack R B ∈ families D V W (pack R A) ∧ openBlocks R (pack R B) = B := by
  obtain ⟨b,w,t⟩ := h
  have p := ordered_pack R b
  have q := (e B b).mp w
  have l := deflates R B
  have y : openBlocks R (pack R B) = B := by
    rcases eq_or_ssubset_of_subset l with a|a
    · exact a
    exact (t _ a ((e _ (l.trans b)).mpr (by rwa [confirms p n]))).elim
  refine ⟨⟨p,q,?_⟩,y⟩
  intro L j r
  have a : L ⊆ pack R A := j.1.trans p
  have d := (adjunction p).mpr (show pack R B ⊆ pack R B from Subset.rfl)
  have f : openBlocks R L ⊂ B := by
    refine ⟨(ordered_open R j.1).trans d,fun m => j.2 ?_⟩
    rw [←confirms a n]
    exact ordered_pack _ m
  exact t _ f ((e _ (f.1.trans b)).mpr (by rwa [confirms a n]))

theorem open_exact (n : R.Nonempty)
    (e : ∀ B ⊆ A, Win D S U B ↔ Win D V W (pack R B))
    (h : P ∈ families D V W (pack R A)) :
    openBlocks R P ∈ families D S U A ∧ pack R (openBlocks R P) = P := by
  obtain ⟨p,w,t⟩ := h
  have a := (adjunction p).mpr p
  have y := confirms p n
  refine ⟨⟨a,(e _ a).mpr (by rwa [y]),?_⟩,y⟩
  intro B j r
  have q : pack R B ⊂ P := by
    refine ⟨(ordered_pack R j.1).trans y.subset,fun m => j.2 ((adjunction p).mpr m)⟩
  exact t _ q ((e _ (j.1.trans a)).mp r)

theorem all_choices (v : ∀ i, (D i).Nonempty) (g : T ⊆ U) (n : R.Nonempty)
    (a : R = rows S A T) (c : Core D S T R) :
    Set.BijOn (pack R) (families D S U A)
      (families D (collapse S R) (U \ T) (pack R A)) := by
  subst R
  have e := fun B (b : B ⊆ A) => compressed v g b c
  refine ⟨fun _ h => (close_exact n e h).1,?_,?_⟩
  · intro X l Y r p
    exact (close_exact n e l).2.symm.trans ((congrArg (openBlocks _) p).trans (close_exact n e r).2)
  intro Q t
  exact ⟨_,open_exact n e t⟩

theorem transfer {Z : Type} (F : Finset I → Z)
    (v : ∀ i, (D i).Nonempty) (g : T ⊆ U) (n : R.Nonempty)
    (a : R = rows S A T) (c : Core D S T R) :
    F '' families D S U A =
      (fun P => F (openBlocks R P)) '' families D (collapse S R) (U \ T) (pack R A) := by
  subst R
  have e := fun B (b : B ⊆ A) => compressed v g b c
  ext z
  constructor
  · rintro ⟨B,h,rfl⟩
    obtain ⟨q,r⟩ := close_exact n e h
    exact ⟨_,q,congrArg F r⟩
  rintro ⟨P,h,rfl⟩
  exact ⟨_,(open_exact n e h).1,rfl⟩

end
end Erdos1189.Incidence
