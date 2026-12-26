import Erdos1189.RowFilter
/-! Delete all entries off the support diagonal. The remaining matrix is arithmetic. -/
namespace Erdos1189.Row
open Finset Erdos1189.Span Erdos1189.Phase
variable {K : Type} [Field K] {Z : Type} {L k m i j n r d : ℕ} {u v : List ℕ} {S T U D : Finset ℕ}
    {b c e : Index} {ξ : K}

def stripe (L k : ℕ) (u : List ℕ) (b : Index) :=
  clip b.support k (balance L (vertices k b u))

def diagonal (U : Finset ℕ) (k : ℕ) :=
  (box k (k+1) (U.sort (· ≤ ·))).map (stripe (period U) k (U.sort (· ≤ ·)))

def rows (U : Finset ℕ) (k : ℕ) :=
  (box k (k+2) (U.sort (· ≤ ·))).filter fun e => decide (period U ∣ load (period U) e)

theorem mem_rows : e ∈ rows U k ↔ On U k (k+1) (period U) e := by
  simp only [rows,List.mem_filter,mem_box (sort_nodup _ _),sort_toFinset,mem_sort,
    decide_eq_true_eq,On,and_assoc]

theorem stripe_mem (d : u.Nodup) (p : b ∈ box k r u) {a : ℚ}
    (m : (e,a) ∈ stripe L k u b) :
    e.support = b.support ∧ a = 1 ∧ On u.toFinset k r L e ∧ ∀ i, b i ≤ e i ∧ e i ≤ b i + 1 := by
  obtain ⟨v,q⟩ := mem_clip.mp m
  obtain ⟨h,t⟩ := in_cube d p v
  obtain ⟨z,_,_,f⟩ := (Phase.member d ((mem_box d).mp p).1).mp v
  exact ⟨Subset.antisymm q.1 t,z,h,f⟩

theorem stripe_read (d : u.Nodup) (p : b ∈ box k r u) (f : v.Nodup)
    (a : b.support = v.toFinset) :
    parse K Z (stripe L k u b) = parse K Z (balance L (vertices k b v)) := by
  have g := ((mem_box d).mp p).1
  have s : v.toFinset ⊆ u.toFinset := a.symm.subset.trans g.1
  rw [stripe,a]
  exact clip_match K _ d f s le_rfl ⟨a.subset,g.2⟩

theorem stripe_hit (d : u.Nodup) (p : b ∈ box k r u) (a : b.support = S) :
    keep (· = S) (stripe L k u b) = stripe L k u b := by
  apply inside
  rintro ⟨e,t⟩ h
  exact (stripe_mem d p h).1.trans a

theorem stripe_miss (d : u.Nodup) (p : b ∈ box k r u) (a : b.support ≠ S) :
    keep (· = S) (stripe L k u b) = [] := by
  apply outside
  rintro ⟨e,t⟩ h q
  exact a ((stripe_mem d p h).1.symm.trans q)

theorem outside_iff (η : IsPrimitiveRoot ξ (period U)) (p : ∀ i ∈ U, 1 < i) (h : e ∈ rows U k) :
    outsideSpan K (period U) e (diagonal U k) ↔ IsCoveringSet e.support := by
  let u := U.sort (· ≤ ·)
  let v := e.support.sort (· ≤ ·)
  have f : v.Nodup := sort_nodup _ _
  have g : e.support = v.toFinset := (sort_toFinset _ _).symm
  have d : u.Nodup := sort_nodup _ _
  have t : u.toFinset = U := sort_toFinset _ _
  have q := mem_rows.mp h
  have s : v.toFinset ⊆ U := g.symm.subset.trans q.1.1
  have y : v.toFinset.card ≤ k := g ▸ q.1.2
  rw [separator K e _ (period U)]
  constructor
  · rintro ⟨l,r,a⟩
    have w : ExactRows (period U) k (k+1) v l := by
      intro b z m
      have j := box_down f (s.trans t.symm.subset) d le_rfl z
      rw [←stripe_read d j f m]
      exact a _ (List.mem_map.mpr ⟨b,j,rfl⟩)
    have z : On v.toFinset k (k+1) (period U) e :=
      ⟨⟨g.subset,q.1.2⟩,fun i m => q.2.1 i (s m),q.2.2⟩
    rw [g]
    exact must_win η p s le_rfl f w z g r
  · intro j
    rw [g] at j
    obtain ⟨l,w,a⟩ := full_relation η p s f j y (k+1)
    refine ⟨l.comp (projectTo (· = e.support)),?_,?_⟩
    · rw [LinearMap.comp_apply,onto_cell,ite_eq_left rfl]
      exact a _ g.subset
    intro C z
    obtain ⟨b,m,rfl⟩ := List.mem_map.mp z
    rw [LinearMap.comp_apply,←through]
    by_cases b0 : b.support = e.support
    · have r := b0.trans g
      rw [stripe_hit d m b0,stripe_read d m f r]
      obtain ⟨v₁,v₂⟩ := (mem_box d).mp m
      exact w _ ((mem_box f).mpr ⟨⟨r.subset,v₁.2⟩,fun i x =>
        v₂ _ (List.mem_toFinset.mp (t.symm.subset (s (List.mem_toFinset.mpr x))))⟩)
    rw [stripe_miss d m b0,parse,map_zero]

theorem flagged_iff (p : ∀ i ∈ U, 1 < i) (h : e ∈ rows U k) :
    accepts (diagonal U k) [(e,1)] = false ↔ IsCoveringSet e.support := by
  rw [reject_iff ℂ e _ (period U),outside_iff (Complex.isPrimitiveRoot_exp _ (period_ne p)) p h]

end Erdos1189.Row
