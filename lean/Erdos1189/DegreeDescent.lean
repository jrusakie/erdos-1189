import Erdos1189.CancelLead
/-! Simultaneous bounded exactness by induction on budget and on the protected coordinates. -/
namespace Erdos1189.Span
noncomputable section
open Finset
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}

theorem exact_degree [Fintype Z] (p : ∀ z i, a z i ≠ 0) (f : u.Nodup)
    (n : ¬ Hittable a k u.toFinset) : ExactFor a k u := by
  induction k generalizing u with
  | zero =>
    intro T m x _ _ v h _
    obtain ⟨y,e,w⟩ := unbounded p n v h
    exact ⟨y,e,w,fun i _ => vanishes e i m⟩
  | succ k ih =>
    rintro T (_|m) x s hl v h d
    · omega
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨y,e,w⟩ := unbounded p n v h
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
      have sm := ih (f.erase i) (fun u' => n (u'.enlarge
        (fun j m => List.mem_toFinset.mpr (List.erase_subset (List.mem_toFinset.mp m))) (Nat.le_succ k)))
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

theorem bounded_identity [Fintype Z] (p : ∀ z i, a z i ≠ 0) (f : u.Nodup)
    (n : ¬ Hittable a k u.toFinset) :
    ∃ y, Legal u.toFinset k y ∧ delta a k u y = cell 0 [] ∧
        ∀ i ∈ u, Below i k y := by
  obtain ⟨y,m,g,q⟩ := exact_degree p f n _ k (cell 0 []) Subset.rfl le_rfl
    (Legal.term (by simp [Valid])) delta_empty (fun _ _ => .atom (by simp) _)
  exact ⟨_,m,g,fun i h => q i (List.mem_toFinset.mpr h)⟩

end
end Erdos1189.Span
