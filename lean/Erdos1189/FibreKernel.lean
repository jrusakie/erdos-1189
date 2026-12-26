import Erdos1189.FibreRadical
/-! The kernel is already generated at low degree. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}


theorem in_range [Fintype Z] (p : ∀ z i, a z i ≠ 0) (f : u.Nodup)
    (n : First a k u.toFinset) (s : T ⊆ u.toFinset) (hl : k ≤ m)
    (h : Made a k u x) (d : ∀ i ∈ T, Below i (m+1) x) :
    ∃ y, Legal u.toFinset k y ∧ delta a k u y = x ∧ ∀ i ∈ T, Below i m y := by
  cases k with
  | zero =>
    obtain ⟨y,e,w⟩ := h
    exact ⟨y,e,w,fun i _ => vanishes e i m⟩
  | succ k =>
    obtain _|m := m
    · omega
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨y,e,w⟩ := h
      exact ⟨y,e,w,by simp⟩
    | @insert i T i0 ind =>
      obtain ⟨a1,a2⟩ := insert_subset_iff.mp s
      have m0 := List.mem_toFinset.mp a1
      have r := List.perm_cons_erase m0
      have e : u.toFinset = insert i (u.erase i).toFinset := by
        ext t
        simpa using r.mem_iff (a:=t)
      have tv : T ⊆ (u.erase i).toFinset := by
        intro j m
        have g := a2 m
        rw [e] at g
        exact (mem_insert.mp g).resolve_left (fun f => i0 (f ▸ m))
      have sm := exact_degree p (f.erase i) (erase_fails n (show (u.erase i).toFinset ⊆ u.toFinset from
        fun _ m => List.mem_toFinset.mpr (List.erase_subset (List.mem_toFinset.mp m))))
      obtain ⟨y,b,eq,l⟩ := ind a2 (fun j t => d j (mem_insert_of_mem t))
      rw [e] at b
      rw [delta_perm r] at eq
      obtain ⟨w,g,q,old,nw⟩ := reduce_degree f.not_mem_erase (f.erase i) tv sm
        (Nat.le_of_succ_le_succ hl) (d i (mem_insert_self _ _)) b eq l
      rw [←e] at g
      rw [←delta_perm r] at q
      refine ⟨w,g,q,fun j t => ?_⟩
      rcases mem_insert.mp t with rfl|u
      · exact nw
      · exact old j u


theorem small_kernel [Fintype Z] [Nonempty Z] (p : First a k u.toFinset)
    (code : ∀ z i, a z i ≠ 0) (d : u.Nodup) (t : k ≤ m)
    (v : Legal u.toFinset k x) (g : atGround x) (l : ∀ i ∈ u, Below i (m+1) x) :
    x ∈ Submodule.span K (columns a k u m) ↔ Vanishing a k u.toFinset x := by
  constructor
  · intro y S b q
    have e : Submodule.span K (columns a k u m) ≤ LinearMap.ker (Span.test S b) := by
      apply Submodule.span_le.mpr
      rintro x ⟨c,_,_,z,rfl⟩
      obtain ⟨i,h,f⟩ := q.hits z
      exact LinearMap.mem_ker.mpr (orthogonal q.size.le b h f (List.mem_toFinset.mp (q.inside h)) _)
    exact LinearMap.mem_ker.mp (e y)
  intro w
  have y := radical p code d v g w
  obtain ⟨b,h,e,t⟩ := in_range code d p Subset.rfl t y
    (fun i r => l i (List.mem_toFinset.mp r))
  have s := span_boundary (a:=a) h (fun i r => t i (List.mem_toFinset.mpr r))
  rwa [e,g] at s

end
end Erdos1189.Fibre
