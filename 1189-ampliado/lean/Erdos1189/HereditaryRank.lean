import Erdos1189.RowFilter
/-! One rank test for a downward-closed family of allowed supports. -/
namespace Erdos1189.Row
open Finset Erdos1189.Span Erdos1189.Phase
variable {K : Type} [Field K] {Z : Type} {L k m i j n r d : ℕ} {u v : List ℕ} {S T U D : Finset ℕ}
    {b c e : Index} {ξ : K}

variable {P : Finset ℕ → Prop} [DecidablePred P]

def Down (P : Finset ℕ → Prop) := ∀ S T, S ⊆ T → P T → P S

def screen (P : Finset ℕ → Prop) [DecidablePred P] (F : List Col) :=
  decide (P ∅) && !(accepts (F.map (keep P)) [(0,1)])

def table (U : Finset ℕ) (k r : ℕ) := Phase.matrix (period U) k r (U.sort (· ≤ ·))

def pass (K : Type) [Field K] (L : ℕ) (P : Finset ℕ → Prop) [DecidablePred P]
    (F : List Col) : Prop := P ∅ ∧ outsideSpan K L 0 (F.map (keep P))

theorem screen_pass (P : Finset ℕ → Prop) [DecidablePred P] (F : List Col) (L : ℕ) :
    screen P F = true ↔ pass ℂ L P F := by
  rw [screen,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',reject_iff ℂ 0 _ L]
  rfl

theorem screen_sep (K : Type) [Field K] (P : Finset ℕ → Prop) [DecidablePred P] (F : List Col) (L : ℕ) :
    pass K L P F ↔ ∃ l : Form K L, l (cell 0 []) ≠ 0 ∧
      (∀ C ∈ F, l (parse K _ C) = 0) ∧ ∀ e : Index, l (cell e []) ≠ 0 → P e.support := by
  rw [pass,separator K 0 _ L]
  constructor
  · rintro ⟨p,l,h,g⟩
    refine ⟨l.comp (projectTo P),?_,fun C m => ?_,fun e t => ?_⟩
    · simpa only [LinearMap.comp_apply,onto_cell,Finsupp.support_zero,ite_eq_left p] using h
    · rw [LinearMap.comp_apply,←through]
      exact g _ (List.mem_map.mpr ⟨C,m,rfl⟩)
    by_contra v
    exact t (by rw [LinearMap.comp_apply,onto_cell,ite_eq_right v,map_zero])
  · rintro ⟨l,h,g,e⟩
    refine ⟨by simpa only [Finsupp.support_zero] using e _ h,l,h,fun C m => ?_⟩
    obtain ⟨B,y,rfl⟩ := List.mem_map.mp m
    have w (B : Col) : l (parse K _ (keep P B)) = l (parse K _ B) := by
      rw [through]
      induction B with
      | nil => simp [parse]
      | cons q B ih =>
        rcases q with ⟨b,t⟩
        rw [parse,map_add,map_add,map_add,ih,map_smul,map_smul,map_smul,onto_cell]
        split
        · rfl
        next m =>
          have z : l (cell b []) = 0 := by by_contra v; exact m (e _ v)
          rw [z,map_zero]
    exact (w _).trans (g B y)

theorem pass_sound (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i) (t : k ≤ m)
    (w : pass K (period U) P (table U k (m+1))) :
    ∃ S ⊆ U, S.card ≤ k ∧ P S ∧ IsCoveringSet S := by
  obtain ⟨l,h,g,p⟩ := (screen_sep K P _ (period U)).mp w
  let u := U.sort (· ≤ ·)
  have d : u.Nodup := sort_nodup _ _
  have s : u.toFinset = U := sort_toFinset _ _
  obtain ⟨e,q⟩ := origin l h u.toFinset k (m+1)
  have a : ZeroOn (period U) k (m+1) u l :=
    fun b y => g _ (List.mem_map.mpr ⟨b,y,rfl⟩)
  exact ⟨e.support,q.1.1.1.trans s.subset,q.1.1.2,p _ q.2.1,highest_wins η v s.subset t d a q⟩

theorem pass_complete (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i) (d : Down P)
    (w : ∃ S ⊆ U, S.card ≤ k ∧ P S ∧ IsCoveringSet S) (r : ℕ) :
    pass K (period U) P (table U k r) := by
  obtain ⟨S,h,t,a,y⟩ := w
  have g : (U.sort (· ≤ ·)).toFinset = U := sort_toFinset _ _
  obtain ⟨l,f,e⟩ := placement_rows η v g.subset (sort_nodup _ _) (h.trans g.symm.subset) y t r
  apply (screen_sep K P _ (period U)).mpr
  refine ⟨l,(e 0).mpr (by simp),fun C m => ?_,fun b u => d _ _ ((e b).mp u) a⟩
  obtain ⟨b,q,rfl⟩ := List.mem_map.mp m
  exact f _ q

theorem screen_sound (v : ∀ i ∈ U, 1 < i) (t : k ≤ m)
    (w : screen P (table U k (m+1)) = true) :
    ∃ S ⊆ U, S.card ≤ k ∧ P S ∧ IsCoveringSet S :=
  pass_sound (Complex.isPrimitiveRoot_exp _ (period_ne v)) v t
    ((screen_pass P _ (period U)).mp w)

theorem screen_complete (v : ∀ i ∈ U, 1 < i) (d : Down P)
    (w : ∃ S ⊆ U, S.card ≤ k ∧ P S ∧ IsCoveringSet S) (r : ℕ) :
    screen P (table U k r) = true :=
  (screen_pass P _ (period U)).mpr
    (pass_complete (Complex.isPrimitiveRoot_exp _ (period_ne v)) v d w r)

theorem screen_iff (v : ∀ i ∈ U, 1 < i) (d : Down P) :
    screen P (table U k (k+1)) = true ↔
      ∃ S ⊆ U, S.card ≤ k ∧ P S ∧ IsCoveringSet S :=
  ⟨screen_sound v le_rfl,fun w => screen_complete v d w _⟩
end Erdos1189.Row
