import Erdos1189.Slices
namespace Erdos1189.Compression
open Finset Matrix Erdos1189.Register Erdos1189.Span Erdos1189.Tape Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {α β γ : Type} {S₀ : Type} [Fintype S₀]
variable {e c b z : Index} {P : Collection} {w : Quote k} {A S T C : Mask}

/-! Realize an arbitrary coefficient function on one rectangular
subalphabet, with zero elsewhere. -/

variable (u : List ℕ) (i : ℕ) (v : List ℕ) (H : ℕ → Finset ℕ) (y : Index → K)

def stitch (a : Index) (t : ℕ) (b : Index) :=
  localize (u++i::v) fun j => if j ∈ u then a j else if i = j then t else b j

def slab :=
  hinge i (fun a : ↥(opts H u) => ⇑a.val) (fun b : ↥(opts H v) => ⇑b.val)
    (fun a t b => if t ∈ H i then y (stitch u i v a.val t b.val) else 0)

theorem slab_size :
    width (slab u i v H y) = (opts H u).card + (opts H v).card := by
  rw [slab,hinge_size,Fintype.card_coe,Fintype.card_coe]

theorem paste_word (s : e.support ⊆ (u++i::v).toFinset)
    {a b : Index} (g : ∀ j ∈ u, e j = a j) (h : ∀ j ∈ v, e j = b j) :
    stitch u i v a (e i) b = e := by
  have t : (stitch u i v a (e i) b).support ⊆ (u++i::v).toFinset := filter_subset _ _
  apply ext_index t s
  intro j m
  rw [stitch,localize_at _ m]
  split
  next v => exact (g j v).symm
  next v =>
    cases List.mem_cons.mp ((List.mem_append.mp m).resolve_left v) with
    | inl t => subst j; simp
    | inr t =>
      split
      · rename_i h; rw [h]
      exact (h j t).symm

theorem portion {a : ↥(opts H u)} (d : u.Nodup) :
    (∀ j ∈ u, e j = a.val j) ↔ localize u e = a.val := by
  have s : (localize u e).support ⊆ u.toFinset := filter_subset _ _
  constructor
  · intro j
    exact ext_index s ((opts_iff d).mp a.property).1 fun l h => (localize_at e h).trans (j _ h)
  intro j l y
  rw [←j,localize_at _ y]

theorem slab_value (d : (u++i::v).Nodup) (s : e.support ⊆ (u++i::v).toFinset) :
    score (slab u i v H y) (u++i::v) e =
      if e ∈ opts H (u++i::v) then y e else 0 := by
  obtain ⟨p,q,m⟩ := List.nodup_append.mp d
  obtain ⟨z,l⟩ := List.nodup_cons.mp q
  have b : i ∉ u := fun h => m i h i List.mem_cons_self rfl
  rw [slab,hinge_score _ _ _ _ _ b z]
  by_cases g : e ∈ opts H (u++i::v)
  · rw [ite_eq_left g]
    have t := ((opts_iff d).mp g).2
    have e₁ : localize u e ∈ opts H u :=
      localize_mem p fun j h => t j (List.mem_append_left _ h)
    have e₂ : localize v e ∈ opts H v :=
      localize_mem l fun j h => t j (List.mem_append_right _ (List.mem_cons_of_mem _ h))
    let a : ↥(opts H u) := ⟨_,e₁⟩
    let c : ↥(opts H v) := ⟨_,e₂⟩
    rw [sum_eq_single a]
    · rw [sum_eq_single c]
      · have h₁ := (portion u H (a:=a) (e:=e) p).mpr rfl
        have h₂ := (portion v H (a:=c) (e:=e) l).mpr rfl
        rw [ite_eq_left (And.intro h₁ h₂),ite_eq_left (t i (by simp)),paste_word u i v s h₁ h₂]
      · intro j _ h
        rw [ite_eq_right (fun k => h (Subtype.ext ((portion v H l).mp k.2).symm))]
      simp
    · intro j _ h
      apply sum_eq_zero
      intro c _
      rw [ite_eq_right (fun k => h (Subtype.ext ((portion u H p).mp k.1).symm))]
    simp
  · rw [ite_eq_right g]
    refine sum_eq_zero fun a _ => sum_eq_zero fun c _ => ?_
    split
    next t =>
      apply ite_eq_right
      intro h
      apply g
      apply (opts_iff d).mpr
      refine ⟨s,fun j y => ?_⟩
      rcases List.mem_append.mp y with y|y
      · rw [t.1 _ y]
        exact ((opts_iff p).mp a.property).2 _ y
      rcases List.mem_cons.mp y with rfl|y
      · exact h
      rw [t.2 _ y]
      exact ((opts_iff l).mp c.property).2 _ y
    rfl

end
end Erdos1189.Compression
