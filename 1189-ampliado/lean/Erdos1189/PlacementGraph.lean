import Erdos1189.PlacementShift
/-! Read the graph using the columns and two shifts only. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}

open Grid Phase
variable {L : ℕ} {ξ : K} {f g : Choice}


abbrev Slice (K : Type) [Field K] (L k : ℕ) (u : List ℕ) := ↥(fixedWindow K L k (k+1+1) u)

def action (L k : ℕ) (u : List ℕ) (b c : Index) (x y : Slice K L k u) : Prop :=
  ∃ w ∈ window K ↥(range L) k k u,
    x.val - project L (bump k c w) ∈ space K ↥(range L) (matrix L k (k+1) u) ∧
    y.val - project L (bump k b w) ∈ space K ↥(range L) (matrix L k (k+1) u)

theorem same_values (v : ∀ i ∈ u.toFinset, i ∣ L) (p : 0 < L)
    (h : IsPrimitiveRoot ξ L) (g : First (Phase.marks L ξ) k u.toFinset) (d : u.Nodup)
    (x : Slice K L k u) {w : Chain K ↥(range L)}
    (z : w ∈ fixedWindow K L k (k+1+1) u) :
    x.val - w ∈ space K ↥(range L) (matrix L k (k+1) u) ↔
      ∀ q : Placement L k u.toFinset, rowRead L ξ q x.val = rowRead L ξ q w := by
  let y : Slice K L k u := ⟨w,z⟩
  change x-y ∈ projectedRelations K L k (k+1) u ↔ _
  rw [projected_kernel (r:=k+1) v p h g d (Nat.le_succ k),LinearMap.mem_ker,map_sub (projectedValues k (k+1) u v p h) x y,
    sub_eq_zero,funext_iff]
  constructor
  · intro j q
    simpa only [on_class] using j (Quot.mk Related q)
  intro j c
  induction c using Quot.inductionOn with
  | _ q => rw [on_class,on_class]; exact j q

theorem shift_surjective (v : ∀ i ∈ u.toFinset, i ∣ L) (p : 0 < L)
    (h : IsPrimitiveRoot ξ L) (g : First (Phase.marks L ξ) k u.toFinset) (d : u.Nodup)
    (a : u.toFinset.card = k) (s : c.support ⊆ u.toFinset)
    (f : Classes L k u.toFinset → K) :
    ∃ w ∈ window K ↥(range L) k k u, ∀ q : Placement L k u.toFinset,
      rowRead L ξ q (project L (bump k c w)) = f (Quot.mk Related q) := by
  have l : Nonempty ↥(range L) := ⟨⟨0,mem_range.mpr p⟩⟩
  let E := Equiv.ofBijective _ ⟨write_inj v p h, write_surj v p h g⟩
  obtain ⟨x,q,t⟩ := interpolate (marks_nonzero (h.ne_zero p.ne') L) g d le_rfl
    (fun y => f (Quot.mk Related (E.symm y)) / sample L ξ (E.symm y) c)
  refine ⟨x,q,fun b => project_same v p h b _ f ?_⟩
  intro r
  rw [read_shift,inherited v p h,t]
  have e : E.symm (writePoint v p h r) = r := E.symm_apply_apply _
  dsimp only
  rw [e,mul_div_cancel₀ _ (sample_ne a p h r s)]

theorem graph_iff (v : ∀ i ∈ u.toFinset, i ∣ L) (p : 0 < L)
    (h : IsPrimitiveRoot ξ L) (g : First (Phase.marks L ξ) k u.toFinset) (d : u.Nodup)
    (a : u.toFinset.card = k) (s : Link L u.toFinset b c)
    (x y : Slice K L k u) :
    action L k u b c x y ↔
      ∀ q : Placement L k u.toFinset, rowRead L ξ q y.val =
        symbol L ξ q b c * rowRead L ξ q x.val := by
  constructor
  · rintro ⟨w,m,i,j⟩ q
    rw [(same_values v p h g d x (shift_fixed s.2.1 m)).mp i q,
      (same_values v p h g d y (shift_fixed s.1 m)).mp j q,symbol_action p h a s]
  intro j
  obtain ⟨w,m,t⟩ := shift_surjective v p h g d a s.2.1.1 (projectedValues k (k+1) u v p h x)
  refine ⟨w,m,(same_values v p h g d x (shift_fixed s.2.1 m)).mpr fun q => ?_,
    (same_values v p h g d y (shift_fixed s.1 m)).mpr fun q => ?_⟩
  · rw [t,on_class]
  rw [j,symbol_action p h a s,t,on_class]

end
end Erdos1189.Fibre
