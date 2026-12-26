import Erdos1189.PlacementGraph
/-! Simultaneous eigenvalues, without a chosen placement in the definition. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}

open Grid Phase
variable {L : ℕ} {ξ : K} {f g : Choice}


def joint (L k : ℕ) (u : List ℕ) (ρ : Index → Index → K) :=
  ∃ x : Slice K L k u, x ∉ projectedRelations K L k (k+1) u ∧
    ∀ b c, Link L u.toFinset b c → action L k u b c x (ρ b c • x)

theorem symbol_on_class (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    (v : ∀ i ∈ U, i ∣ L) (s : Link L U b c)
    {q q' : Placement L k U} (e : Quot.mk Related q = Quot.mk Related q') :
    symbol L ξ q b c = symbol L ξ q' b c :=
  congrArg (Quot.lift (fun t => symbol L ξ t b c)
    (fun _ _ => symbol_related p h v s)) e

theorem joint_iff (v : ∀ i ∈ u.toFinset, i ∣ L) (p : 0 < L)
    (h : IsPrimitiveRoot ξ L) (g : First (Phase.marks L ξ) k u.toFinset) (d : u.Nodup)
    (a : u.toFinset.card = k) (ρ : Index → Index → K) :
    joint L k u ρ ↔ ∃ q : Placement L k u.toFinset,
      ∀ b c, Link L u.toFinset b c → ρ b c = symbol L ξ q b c := by
  constructor
  · rintro ⟨x,n,f⟩
    rw [projected_kernel (r:=k+1) v p h g d (Nat.le_succ k),LinearMap.mem_ker,funext_iff] at n
    obtain ⟨y,e⟩ := not_forall.mp n
    obtain ⟨q,rfl⟩ := Quot.mk_surjective y
    rw [on_class,Pi.zero_apply] at e
    refine ⟨q,fun b c t => ?_⟩
    have r := (graph_iff v p h g d a t _ _).mp (f b c t) q
    change rowRead L ξ q (ρ b c • x.val) = _ at r
    rw [map_smul,smul_eq_mul] at r
    exact mul_right_cancel₀ e r
  rintro ⟨q,f⟩
  let y (t : Classes L k u.toFinset) : K := if t = Quot.mk Related q then 1 else 0
  obtain ⟨x,e⟩ := all_classes (r:=k+1) v p h g d (Nat.le_succ k) y
  refine ⟨x,?_,fun b c t => (graph_iff v p h g d a t _ _).mpr fun q' => ?_⟩
  · rw [projected_kernel (r:=k+1) v p h g d (Nat.le_succ k),LinearMap.mem_ker,e]
    intro n
    have w := congrFun n (Quot.mk Related q)
    simp [y] at w
  change rowRead L ξ q' (ρ b c • x.val) = _
  rw [map_smul,smul_eq_mul,←on_class (r:=k+1) v p h,e,f b c t]
  by_cases z : Quot.mk Related q' = Quot.mk Related q
  · rw [symbol_on_class p h v t z]
  simp [y,z]

end
end Erdos1189.Fibre
