import Erdos1189.FibreTest
import Mathlib.LinearAlgebra.Dimension.Constructions
/-! Read all values by a single linear map. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}


def window (K Z : Type) [Field K] (k m : ℕ) (u : List ℕ) :
    Submodule K (Chain K Z) where
  carrier := {x | Legal u.toFinset k x ∧ atGround x ∧ ∀ i ∈ u, Below i m x}
  zero_mem' := ⟨.zero _ _,map_zero _,fun i _ => .zero _ _⟩
  add_mem' := by
    rintro x y ⟨p,h,s⟩ ⟨q,g,t⟩
    exact ⟨p.add q,by rw [atGround,map_add,h,g],fun i v => (s i v).add (t i v)⟩
  smul_mem' := by
    rintro t x ⟨p,h,s⟩
    exact ⟨p.scale _,by rw [atGround,map_smul,h],fun i v => (s i v).scale _⟩

def observe (a : Z → ℕ → K) (k : ℕ) (U : Finset ℕ) :
    Chain K Z →ₗ[K] (Point a k U → K) :=
  LinearMap.pi fun p => Span.test p.val.1 p.val.2

theorem interpolate [Fintype Z] [Nonempty Z] (code : ∀ z i, a z i ≠ 0) (p : First a k u.toFinset)
    (d : u.Nodup) (m : k ≤ r) (f : Point a k u.toFinset → K) :
    ∃ x ∈ window K Z k r u, observe a k u.toFinset x = f := by
  let _ : Finite (Point a k u.toFinset) := point_finite p
  let _ := Fintype.ofFinite (Point a k u.toFinset)
  choose x v g l t using point_peak code p d m
  refine ⟨∑ q, f q • x q,(window ..).sum_mem fun q _ =>
    (window ..).smul_mem _ ⟨v q,g q,l q⟩,?_⟩
  ext b
  rw [map_sum,Finset.sum_apply]
  simp only [map_smul,observe,LinearMap.pi_apply,t,smul_eq_mul,mul_ite,
    mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]

def display (a : Z → ℕ → K) (k r : ℕ) (u : List ℕ) :
    window K Z k (r+1) u →ₗ[K] (Point a k u.toFinset → K) :=
  (observe a k u.toFinset).comp (window K Z k (r+1) u).subtype

def relations (a : Z → ℕ → K) (k r : ℕ) (u : List ℕ) :=
  (Submodule.span K (columns a k u r)).comap (window K Z k (r+1) u).subtype

theorem kernel [Fintype Z] [Nonempty Z] (code : ∀ z i, a z i ≠ 0) (p : First a k u.toFinset)
    (d : u.Nodup) (m : k ≤ r) : relations a k r u = LinearMap.ker (display a k r u) := by
  ext x
  obtain ⟨v,g,l⟩ := x.property
  rw [LinearMap.mem_ker,funext_iff]
  change x.val ∈ Submodule.span K (columns a k u r) ↔
    ∀ q : Point a k u.toFinset, Span.test q.val.1 q.val.2 x.val = 0
  rw [small_kernel p code d m v g l]
  exact ⟨fun h q => h _ _ q.property,fun h S t b => h ⟨(S,t),b⟩⟩

theorem full_values [Fintype Z] [Nonempty Z] (code : ∀ z i, a z i ≠ 0) (p : First a k u.toFinset)
    (d : u.Nodup) (m : k ≤ r) : Function.Surjective (display a k r u) := by
  intro f
  obtain ⟨x,h,g⟩ := interpolate code p d (m.trans (Nat.le_succ r)) f
  exact ⟨⟨x,h⟩,g⟩


def defect {V : Type} [AddCommGroup V] [Module K V] (S : Submodule K V) :=
  Module.finrank K (V ⧸ S)

theorem defect_surjective {V ι : Type} [AddCommGroup V] [Module K V] [Finite ι]
    (f : V →ₗ[K] (ι → K)) (g : Function.Surjective f) :
    defect (LinearMap.ker f) = Nat.card ι := by
  let _ := Fintype.ofFinite ι
  rw [defect,(f.quotKerEquivOfSurjective g).finrank_eq,Module.finrank_pi,Nat.card_eq_fintype_card]

def dropRank {V : Type} [AddCommGroup V] [Module K V] (M : Submodule K V)
    (S : Submodule K M) := defect (K:=K) (V:=↥M) S

theorem drop_surjective {V ι : Type} [AddCommGroup V] [Module K V] [Finite ι]
    (M : Submodule K V) (f : M →ₗ[K] (ι → K)) (g : Function.Surjective f) :
    dropRank M (LinearMap.ker f) = Nat.card ι :=
  defect_surjective (V:=↥M) (K:=K) (ι:=ι) f g

theorem number [Fintype Z] [Nonempty Z] (code : ∀ z i, a z i ≠ 0) (p : First a k u.toFinset)
    (d : u.Nodup) (m : k ≤ r) :
    dropRank (window K Z k (r+1) u) (relations a k r u) =
      Nat.card (Point a k u.toFinset) := by
  let _ : Finite (Point a k u.toFinset) := point_finite p
  rw [kernel code p d m]
  exact drop_surjective (window K Z k (r+1) u) (display a k r u) (full_values code p d m)
end
end Erdos1189.Fibre
