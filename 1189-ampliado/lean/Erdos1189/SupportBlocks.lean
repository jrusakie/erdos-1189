import Erdos1189.FullColumns
/-! Restrict a dependence to the columns with exactly its maximal support.
Subtract one in every occupied coordinate before using bounded exactness. -/
namespace Erdos1189.Row
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {L k m i j n r d : ℕ} {u v : List ℕ} {S T U D : Finset ℕ}
    {b c e : Index} {ξ : K}

variable {l : Form K L}

theorem kill_column (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    (w : ExactRows L k (m+1) u l) (f : u.Nodup) (t : u.toFinset.card ≤ k)
    (v : b ∈ box k m u) (z : ↥(range L)) :
    l (project L (bump k (stepAll u.toFinset)
      (product (Phase.marks L ξ) k z u (cell b [])))) = 0 := by
  obtain ⟨q,r⟩ := up v f t
  have y := w _ q r
  obtain ⟨c,d,e⟩ := rescale (h.ne_zero p.ne') z (b+stepAll u.toFinset) k u
  rw [read_balance,←projected (z:=z.val) h,e,map_smul,map_smul,smul_eq_mul] at y
  rw [bump_product,bump_cell,ite_eq_left ((mem_box f).mp q).1.2]
  exact (mul_eq_zero.mp y).resolve_left d

theorem independent (p : 0 < L) (h : IsPrimitiveRoot ξ L) (t : k ≤ m)
    (d : u.Nodup) (n : ¬ Hittable (Phase.marks L ξ) k u.toFinset)
    (w : ExactRows L k (m+1) u l) (q : On u.toFinset k (m+1) L e)
    (a : e.support = u.toFinset) : l (cell e []) = 0 := by
  obtain ⟨b,y,z,g⟩ := down a q.1.2 q.2.1
  have v := all_cells (marks_nonzero (h.ne_zero p.ne') L) d n t y
    (fun i r => z i (List.mem_toFinset.mpr r))
  let J := l.comp ((project L).comp (bump k (stepAll u.toFinset)))
  have f : Submodule.span K (columns (Phase.marks L ξ) k u m) ≤ LinearMap.ker J := by
    apply Submodule.span_le.mpr
    rintro x ⟨c,u₀,u₁,j,rfl⟩
    exact LinearMap.mem_ker.mpr (kill_column p h w d (a ▸ q.1.2) ((mem_box d).mpr ⟨u₀,u₁⟩) j)
  have x := LinearMap.mem_ker.mp (f v)
  dsimp only [J,LinearMap.comp_apply] at x
  rwa [bump_cell,g,ite_eq_left q.1.2,project_cell,ite_eq_left q.2.2] at x

theorem must_win (h : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i) (s : u.toFinset ⊆ U) (t : k ≤ m)
    (d : u.Nodup) {l : Form K (period U)} (w : ExactRows (period U) k (m+1) u l)
    (q : On u.toFinset k (m+1) (period U) e) (a : e.support = u.toFinset)
    (r : l (cell e []) ≠ 0) : IsCoveringSet u.toFinset := by
  have p := Nat.pos_of_ne_zero (period_ne v)
  by_contra n
  apply r
  apply independent p h t d _ w q a
  rw [Phase.encoded p h (fun _ z => divides_period (s z))]
  rintro ⟨S,j,_,g⟩
  obtain ⟨_,x,y⟩ := (Grid.period_iff v (j.trans s)).mp g
  apply n
  refine ⟨fun _ z => v _ (s z),x,fun z => ?_⟩
  obtain ⟨i,u,w⟩ := y z
  exact ⟨i,j u,w⟩


theorem placement_rows (w : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i) (s : u.toFinset ⊆ U) (d : u.Nodup)
    (vS : S ⊆ u.toFinset) (h : IsCoveringSet S) (t : S.card ≤ k) (r : ℕ) :
    ∃ l : Form K (period U), (∀ b ∈ box k r u, l (parse K _ (balance (period U) (vertices k b u))) = 0) ∧
      ∀ e : Index, l (cell e []) ≠ 0 ↔ e.support ⊆ S := by
  let L := period U
  have p : 0 < L := Nat.pos_of_ne_zero (period_ne v)
  have ne : ξ ≠ 0 := w.ne_zero p.ne'
  obtain ⟨a,_,y⟩ := (Grid.period_iff v (vS.trans s)).mpr h
  let f (i : ℕ) := letter L ξ (a i) i
  have g : Submodule.span K (columns (Phase.marks L ξ) k u r) ≤
      LinearMap.ker (Erdos1189.Span.test S f) := by
    apply Submodule.span_le.mpr
    rintro x ⟨b,_,_,z,rfl⟩
    obtain ⟨i,m,e⟩ := y _ z.property
    have eq : f i = Phase.marks L ξ z i := by
      unfold f Phase.marks
      rw [←e,letter_mod w p (divides_period (s (vS m)))]
    exact LinearMap.mem_ker.mpr (orthogonal t f m eq (List.mem_toFinset.mp (vS m)) _)
  refine ⟨Erdos1189.Span.test S f,fun b m => ?_,fun c => ?_⟩
  · exact LinearMap.mem_ker.mp (g (unproject p w d
      (space_mem K _ (List.mem_map.mpr ⟨b,m,rfl⟩))))
  rw [test_cell,Erdos1189.Span.weight]
  split
  next b => exact iff_of_true (prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (letter_ne ne)) b
  next b => exact iff_of_false (not_not.mpr rfl) b

theorem full_relation (w : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i) (s : u.toFinset ⊆ U) (d : u.Nodup)
    (h : IsCoveringSet u.toFinset) (t : u.toFinset.card ≤ k) (r : ℕ) :
    ∃ l : Form K (period U), (∀ b ∈ box k r u, l (parse K _ (balance (period U) (vertices k b u))) = 0) ∧
      ∀ e : Index, e.support ⊆ u.toFinset → l (cell e []) ≠ 0 := by
  obtain ⟨l,w,f⟩ := placement_rows w v s d Subset.rfl h t r
  exact ⟨l,w,fun e => (f e).mpr⟩
end
end Erdos1189.Row
