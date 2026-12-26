import Erdos1189.PlacementProject
/-! Class functions are exactly the quotient for the arithmetic matrix. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}

open Grid Phase
variable {L : ℕ} {ξ : K} {f g : Choice}


def projectedRelations (K : Type) [Field K] (L k r : ℕ) (u : List ℕ) :=
  (space K ↥(range L) (matrix L k r u)).comap (fixedWindow K L k (r+1) u).subtype

theorem projected_kernel (v : ∀ i ∈ u.toFinset, i ∣ L) (p : 0 < L)
    (h : IsPrimitiveRoot ξ L) (g : First (Phase.marks L ξ) k u.toFinset) (d : u.Nodup)
    (m : k ≤ r) :
    projectedRelations K L k r u = LinearMap.ker (projectedValues k r u v p h) := by
  have l : Nonempty ↥(range L) := ⟨⟨0,mem_range.mpr p⟩⟩
  ext x
  have e := mem_fixed.mp x.property
  obtain ⟨s,w,t⟩ := e.1
  have b := small_kernel g (marks_nonzero (h.ne_zero p.ne') L) d m s w t
  rw [LinearMap.mem_ker,funext_iff]
  change x.val ∈ space K ↥(range L) (matrix L k r u) ↔ _
  constructor
  · intro y c
    induction c using Quot.inductionOn with
    | _ q =>
      rw [on_class,inherited v p h]
      have f := (writePoint v p h q).property
      exact b.mp (unproject p h d y) _ _ f
  intro y
  have c : Vanishing (Phase.marks L ξ) k u.toFinset x.val := by
    intro T f a
    obtain ⟨q,j⟩ := write_surj v p h g ⟨(T,f),a⟩
    have r := y (Quot.mk Related q)
    rw [on_class,inherited v p h,j] at r
    exact r
  have f := projected_mem p h d (b.mpr c)
  rwa [e.2] at f

theorem project_same (v : ∀ i ∈ U, i ∣ L) (p : 0 < L)
    (h : IsPrimitiveRoot ξ L) (c : Placement L k U) (x : Chain K ↥(range L))
    (f : Classes L k U → K) (e : ∀ b : Placement L k U, rowRead L ξ b x = f (Quot.mk Related b)) :
    rowRead L ξ c (project L x) = f (Quot.mk Related c) := by
  have b : ∀ n ∈ range L, rowRead L ξ c (rotate L ξ n x) = f (Quot.mk Related c) := by
    intro n m
    have w := (mem_range.mp m).le
    have t := e (associated v p c w)
    rw [same_class] at t
    have z := adjoint (f:=c.val.2) p h (fun i y => v i (c.property.inside y)) w x
    exact z.symm.trans t
  rw [average h p,map_smul,map_sum,sum_congr rfl b,sum_const,card_range,←Nat.cast_smul_eq_nsmul K,
    inv_smul_smul₀ (invertible_length h p)]

theorem all_classes (v : ∀ i ∈ u.toFinset, i ∣ L) (p : 0 < L)
    (h : IsPrimitiveRoot ξ L) (g : First (Phase.marks L ξ) k u.toFinset) (d : u.Nodup)
    (m : k ≤ r) : Function.Surjective (projectedValues k r u v p h) := by
  intro f
  have l : Nonempty ↥(range L) := ⟨⟨0,mem_range.mpr p⟩⟩
  let E := Equiv.ofBijective _ ⟨write_inj v p h, write_surj v p h g⟩
  obtain ⟨x,q,t⟩ := interpolate (marks_nonzero (h.ne_zero p.ne') L) g d (m.trans (Nat.le_succ r))
    (fun y => f (Quot.mk Related (E.symm y)))
  refine ⟨⟨_,to_fixed q⟩,?_⟩
  ext c
  induction c using Quot.inductionOn with
  | _ b =>
    rw [on_class]
    apply project_same v p h
    intro w
    rw [inherited v p h,t]
    exact congrArg (fun y => f (Quot.mk Related y)) (E.symm_apply_apply w)


theorem projected_number (v : ∀ i ∈ u.toFinset, i ∣ L) (p : 0 < L)
    (h : IsPrimitiveRoot ξ L) (g : First (Phase.marks L ξ) k u.toFinset) (d : u.Nodup)
    (m : k ≤ r) :
    dropRank (fixedWindow K L k (r+1) u) (projectedRelations K L k r u) =
      Nat.card (Classes L k u.toFinset) := by
  let _ := class_finite v p h g
  rw [projected_kernel v p h g d m]
  exact drop_surjective (fixedWindow K L k (r+1) u) _ (all_classes v p h g d m)

theorem both (u : List ℕ) (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (g : initial k u.toFinset) (m : k ≤ r)
    {ξ : ℂ} (h : IsPrimitiveRoot ξ (period u.toFinset)) :
    let L := period u.toFinset
    dropRank (window ℂ ↥(range L) k (r+1) u) (relations (Phase.marks L ξ) k r u) =
        Nat.card (Placement L k u.toFinset) ∧
    dropRank (fixedWindow ℂ L k (r+1) u) (projectedRelations ℂ L k r u) =
        Nat.card (Classes L k u.toFinset) := by
  have b (i : ℕ) (n : i ∈ u.toFinset) : i ∣ period u.toFinset := divides_period n
  have p := Nat.pos_of_ne_zero (period_ne v)
  have f := (first_iff v h).mpr g
  exact ⟨unprojected b p h f d rfl m,projected_number b p h f d m⟩

theorem irreducible_classes (d : u.Nodup) (e : u.toFinset = U)
    (w : IsIrreducibleCoveringSet U) (t : U.card = k) :
    dropRank (fixedWindow ℂ (period U) k (k+1) u)
      (projectedRelations ℂ (period U) k k u) = Nat.card (Classes (period U) k U) := by
  subst U
  have g : initial k u.toFinset := by
    intro S s y
    have z := Subset.antisymm s (Classical.byContradiction fun n => w.2 _ ⟨s,n⟩ y)
    rw [z,t]
  exact (both u d w.1.1 g le_rfl (Complex.isPrimitiveRoot_exp _ (period_ne w.1.1))).2

end
end Erdos1189.Fibre
