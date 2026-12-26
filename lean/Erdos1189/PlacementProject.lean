import Erdos1189.PlacementCharacter
/-! Read the functions on translation classes from the balanced part. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}

open Grid Phase
variable {L : ℕ} {ξ : K} {f g : Choice}


def fixedWindow (K : Type) [Field K] (L k m : ℕ) (u : List ℕ) :=
  window K ↥(range L) k m u ⊓ LinearMap.ker (project L - LinearMap.id)

theorem mem_fixed {x : Chain K ↥(range L)} :
    x ∈ fixedWindow K L k m u ↔ x ∈ window K ↥(range L) k m u ∧ project L x = x := by
  rw [fixedWindow,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.sub_apply,
    LinearMap.id_apply,sub_eq_zero]

theorem face_project {F : Index → Prop} (g : within F x) (L : ℕ) : within F (project L x) := by
  apply under g
  · rw [map_zero]; exact .zero _
  · intros y w v u; rw [map_add]; exact .plus v u
  intro t b l m
  rw [map_smul,project_cell]
  apply within.smul
  split
  · exact .atom m _
  exact .zero _

theorem project_twice (x : Chain K Z) (L : ℕ) : project L (project L x) = project L x := by
  induction x using build with
  | h0 => simp
  | add y w v u => simp only [map_add,v,u]
  | mul t b l =>
    rw [map_smul,map_smul,project_cell]
    split
    next v => rw [project_cell,ite_eq_left v]
    · rw [map_zero]

theorem project_ground (x : Chain K Z) (L : ℕ) : ground (project L x) = project L (ground x) := by
  induction x using build with
  | h0 => simp
  | add y w v u => simp only [map_add,v,u]
  | mul t b l =>
    rw [map_smul,map_smul,map_smul,map_smul,project_cell,ground_cell]
    cases l <;> split <;> simp [ground_cell,project_cell, *]

theorem to_fixed {x : Chain K ↥(range L)} (g : x ∈ window K ↥(range L) k m u) :
    project L x ∈ fixedWindow K L k m u := by
  obtain ⟨p,h,s⟩ := g
  exact mem_fixed.mpr ⟨⟨face_project p _,by rw [atGround,project_ground,h],
    fun i m => face_project (s i m) _⟩,project_twice ..⟩

def rowRead (L : ℕ) (ξ : K) (q : Placement L k U) :
    Chain K ↥(range L) →ₗ[K] K :=
  Span.test q.val.1 (glyph L ξ q.val.1 q.val.2)

theorem representative (v : ∀ i ∈ U, i ∣ L) (p : 0 < L)
    (h : IsPrimitiveRoot ξ L) {b c : Placement L k U} (g : Related b c) :
    (rowRead L ξ b).comp (project L) = (rowRead L ξ c).comp (project L) := by
  obtain ⟨n,w,e,t⟩ := g
  apply LinearMap.ext
  intro x
  have l : ∀ i ∈ b.val.1, i ∣ L := fun i m => v i (b.property.inside m)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,rowRead,rowRead,e,t,adjoint p h l w,rotated_project h]

def orbitRead (k : ℕ) (v : ∀ i ∈ U, i ∣ L) (p : 0 < L)
    (h : IsPrimitiveRoot ξ L) : Classes L k U → Chain K ↥(range L) →ₗ[K] K :=
  Quot.lift (fun b => (rowRead L ξ b).comp (project L)) (fun _ _ g => representative v p h g)


def projectedValues (k r : ℕ) (u : List ℕ) (v : ∀ i ∈ u.toFinset, i ∣ L)
    (p : 0 < L) (h : IsPrimitiveRoot ξ L) :
    fixedWindow K L k (r+1) u →ₗ[K] (Classes L k u.toFinset → K) :=
  (LinearMap.pi (orbitRead k v p h)).comp (fixedWindow K L k (r+1) u).subtype

theorem on_class (v : ∀ i ∈ u.toFinset, i ∣ L) (p : 0 < L)
    (h : IsPrimitiveRoot ξ L) (c : Placement L k u.toFinset)
    (x : fixedWindow K L k (r+1) u) :
    projectedValues k r u v p h x (Quot.mk Related c) = rowRead L ξ c x.val := by
  change rowRead L ξ c (project L x.val) = _
  rw [(mem_fixed.mp x.property).2]

theorem inherited (v : ∀ i ∈ U, i ∣ L) (p : 0 < L)
    (h : IsPrimitiveRoot ξ L) (c : Placement L k U) (x : Chain K ↥(range L)) :
    rowRead L ξ c x = observe (Phase.marks L ξ) k U x (writePoint v p h c) := rfl

end
end Erdos1189.Fibre
