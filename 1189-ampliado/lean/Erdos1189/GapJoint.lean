import Erdos1189.GapTags
namespace Erdos1189.RankGap
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open scoped Classical
variable {F G : List Col} {E : List Mask} {f : Mask → Col} {Q : Mask → Prop}

/-! The derivative is ONE column per marked row. Its components
are indexed by deleted labels. -/

def joint (S : Mask) : Col :=
  (S.sort (· ≤ ·)).flatMap fun i => tag i (point (S.erase i))

theorem append (K Z : Type) [Field K] (B C : Col) :
    parse K Z (B ++ C) = parse K Z B + parse K Z C := by
  induction B with
  | nil => simp [parse]
  | cons p B ih => rw [List.cons_append,parse,ih,parse,add_assoc]

theorem spread (K Z : Type) [Field K] (f : ℕ → Col) (u : List ℕ) (d : u.Nodup) :
    parse K Z (u.flatMap f) = ∑ i ∈ u.toFinset, parse K Z (f i) := by
  induction u with
  | nil => simp [parse]
  | cons i u ih =>
    obtain ⟨h,n⟩ := List.nodup_cons.mp d
    rw [List.flatMap_cons,append,ih n,List.toFinset_cons,sum_insert (by simpa using h)]

theorem raised (K Z : Type) [Field K] (S : Mask) :
    parse K Z (joint S) = ∑ i ∈ S, parse K Z (tag i (point (S.erase i))) := by
  rw [joint,spread K Z _ _ (sort_nodup _ _),sort_toFinset]

theorem part (K Z : Type) [Field K] (S : Mask) (i : ℕ) :
    projectAt K Z i (parse K Z (joint S)) =
    if i ∈ S then parse K Z (point (S.erase i)) else 0 := by
  rw [raised,map_sum]
  simp only [projected,sum_ite_eq']

def prior (S : Mask) := ∃ i ∈ S, IsCoveringSet (S.erase i)

theorem falls (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (l : ∀ i ∈ U, i ≤ m+2) (t : k ≤ m) (y : S ∈ U.powersetCard k)
    (q : ¬ prior S) :
    parse K ↥(range (period U)) (joint S) ∈ space K _ (repeatAt U (table U (k-1) (m+1))) := by
  obtain ⟨s,c⟩ := mem_powersetCard.mp y
  rw [raised]
  apply Submodule.sum_mem
  intro i h
  have a : S.erase i ∈ U.powersetCard (k-1) := mem_powersetCard.mpr
    ⟨(erase_subset _ _).trans s,by rw [card_erase_of_mem h,c]⟩
  exact enters i (s h) (absent η v l ((Nat.sub_le _ _).trans t) a (fun b => q ⟨_,h,b⟩))

theorem rises (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (y : S ∈ U.powersetCard k) (p : prior S) (r : ℕ) :
    dual K (period U) (repeatAt U (table U (k-1) r)) U k joint S := by
  obtain ⟨s,c⟩ := mem_powersetCard.mp y
  obtain ⟨i,h,b⟩ := p
  have a : S.erase i ∈ U.powersetCard (k-1) := mem_powersetCard.mpr
    ⟨(erase_subset _ _).trans s,by rw [card_erase_of_mem h,c]⟩
  obtain ⟨g,f,x,z⟩ := separates η v a b r
  refine ⟨g.comp (projectAt _ _ i),?_,?_,?_⟩
  · intro C j
    obtain ⟨j,_,B,w,rfl⟩ := repeated.mp j
    rw [LinearMap.comp_apply,projected]
    split
    · exact f B w
    exact map_zero g
  · rw [LinearMap.comp_apply,part,ite_eq_left h]
    exact x
  intro T w n
  obtain ⟨u,d⟩ := mem_powersetCard.mp w
  rw [LinearMap.comp_apply,part]
  split
  next m =>
    apply z _ (mem_powersetCard.mpr ⟨(erase_subset _ _).trans u,by rw [card_erase_of_mem m,d]⟩)
    intro e
    exact n ((insert_erase m).symm.trans ((congrArg (insert i) e).trans (insert_erase h)))
  exact map_zero g

end Erdos1189.RankGap
