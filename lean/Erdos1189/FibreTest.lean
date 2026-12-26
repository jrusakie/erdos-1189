import Erdos1189.FibreKernel
/-! Distinct points are separated by the peaking polynomials. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}


abbrev Point (a : Z → ℕ → K) (k : ℕ) (U : Finset ℕ) :=
  {p : Finset ℕ × (ℕ → K) // Fits a k U p.1 p.2}

theorem point_ext {p q : Point a k U} (e : ∀ i ∈ U, p.val.2 i = q.val.2 i) : p = q := by
  have t : p.val.2 = q.val.2 := by
    funext i
    by_cases h : i ∈ U
    · exact e i h
    exact (p.property.off _ (fun m => h (p.property.inside m))).trans
      (q.property.off _ (fun m => h (q.property.inside m))).symm
  apply Subtype.ext
  apply Prod.ext _ t
  ext i
  constructor
  · intro h
    by_contra v
    exact p.property.on i h (by rw [t,q.property.off i v])
  intro h
  by_contra v
  exact q.property.on i h (by rw [←t,p.property.off i v])

theorem point_finite [Fintype Z] (p : First a k U) : Finite (Point a k U) := by
  have pick (q : Point a k U) (i : ↥U) : ∃ w : Option Z,
      q.val.2 i.val = w.elim 0 (fun z => a z i.val) := by
    by_cases h : i.val ∈ q.val.1
    · obtain ⟨z,g,_⟩ := private_hit p q.property h
      exact ⟨some z,g⟩
    exact ⟨none,q.property.off _ h⟩
  choose f h using pick
  apply Finite.of_injective f
  intro u v e
  apply point_ext
  intro i m
  have q := h u ⟨i,m⟩
  rw [e] at q
  exact q.trans (h v ⟨i,m⟩).symm

theorem made_eval (q : Fits a k u.toFinset T s) (g : atGround x)
    (w : Made a k u x) : Span.test T s x = 0 := by
  obtain ⟨y,h,rfl⟩ := w
  choose r l using fun i => max_deg y i
  have t := span_boundary (a:=a) (r:=u.toFinset.sup r) h
    (fun i m => (l i).mono (le_sup (f:=r) (List.mem_toFinset.mpr m)))
  rw [g] at t
  have e : Submodule.span K (columns a k u (u.toFinset.sup r)) ≤
      LinearMap.ker (Span.test T s) := by
    apply Submodule.span_le.mpr
    rintro x ⟨c,_,_,z,rfl⟩
    obtain ⟨i,b,f⟩ := q.hits z
    exact LinearMap.mem_ker.mpr (orthogonal q.size.le s b f (List.mem_toFinset.mp (q.inside b)) _)
  exact LinearMap.mem_ker.mp (e t)

theorem forced_entry (q : Fits a k u.toFinset T s) (g : atGround x)
    (r : Eigen a k u x t) (v : Span.test T s x ≠ 0) (m : i ∈ u) : s i = t i := by
  have h : atGround (factor k i (t i) x) := by
    rw [atGround,factor_apply,map_sub,ground_bump,map_smul,g]
  have z := made_eval q h (r i m)
  rw [factor_apply,map_sub,test_bump q.size.le,scalar_step q,map_smul,smul_eq_mul,←sub_mul] at z
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right v)

theorem point_peak [Nonempty Z] (code : ∀ z i, a z i ≠ 0) (p : First a k u.toFinset)
    (d : u.Nodup) (m : k ≤ r) (q : Point a k u.toFinset) :
    ∃ x : Chain K Z, Legal u.toFinset k x ∧ atGround x ∧ (∀ i ∈ u, Below i r x) ∧
        ∀ b : Point a k u.toFinset, Span.test b.val.1 b.val.2 x = if q = b then 1 else 0 := by
  obtain ⟨h,n⟩ := singles p q.property
  let y := peak a k u q.val.1 h
  let c := (Span.test q.val.1 q.val.2 y)⁻¹
  have g : atGround y := face_ground ..
  have v : Legal u.toFinset k y := face_valid q.property _
  refine ⟨c • y,v.scale c,by rw [atGround,map_smul,g],
    fun i _ => (peak_degree (h:=h) q.property d m i).scale c,fun b => ?_⟩
  rw [map_smul,smul_eq_mul]
  split
  next e =>
    subst b
    exact inv_mul_cancel₀ (peak_ne code d q.property n)
  next e =>
    apply mul_eq_zero_of_right
    by_contra w
    exact e (point_ext fun i t =>
      (forced_entry b.property g (peak_eigen q.property n) w (List.mem_toFinset.mp t)).symm)

end
end Erdos1189.Fibre
