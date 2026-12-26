import Erdos1189.Eliminate
/-! Generating the bounded exponents with an early support check. -/
namespace Erdos1189.Span
open Finset
variable {Z : Type} {a : Z → ℕ → ℚ} {u v : List ℕ} {S T U : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {x y w : Chain ℚ Z}
variable {P Q L : Col} {F : List Col}

def put (i n : ℕ) (b : Index) : Index :=
  let f (j : ℕ) := b j + if i = j then n else 0
  ⟨(insert i b.support).filter fun j => f j ≠ 0, f, by
    intro j
    rw [mem_filter,and_iff_right_iff_imp]
    intro h
    by_cases v : i = j
    · exact mem_insert.mpr (.inl v.symm)
    · apply mem_insert.mpr
      right
      rw [Finsupp.mem_support_iff]
      simpa [f,v] using h⟩

theorem put_eq (i n : ℕ) (b : Index) : put i n b = b + step i n := by
  ext j
  rw [Finsupp.add_apply,step,Finsupp.single_apply]
  rfl

theorem put_at (t : i ∉ b.support) : put i n b i = n := by
  rw [put_eq,Finsupp.add_apply,step_at,Finsupp.notMem_support_iff.mp t,zero_add]

theorem put_off (v : i ≠ j) : put i n b j = b j := by
  rw [put_eq,Finsupp.add_apply,step_off v,add_zero]

def box (k r : ℕ) : List ℕ → List Index
  | [] => [0]
  | i::u =>
    (box k r u).flatMap fun b =>
      ((List.range (r+1)).map fun n => put i n b).filter fun c => decide (c.support.card ≤ k)

theorem mem_box (f : u.Nodup) :
    b ∈ box k r u ↔ Valid u.toFinset k b ∧ ∀ i ∈ u, b i ≤ r := by
  induction u generalizing b with
  | nil =>
    simp [box,Valid]
    intro h
    simp [h]
  | cons i u ih =>
    obtain ⟨e,g⟩ := List.nodup_cons.mp f
    simp only [box,List.mem_flatMap,List.mem_filter,List.mem_map,List.mem_range,
      Nat.lt_succ_iff,decide_eq_true_eq,ih g,List.toFinset_cons]
    constructor
    · rintro ⟨c,⟨h,s⟩,⟨n,t,rfl⟩,v⟩
      have l : i ∉ c.support := fun m => e (List.mem_toFinset.mp (h.1 m))
      refine ⟨⟨?_,v⟩,fun j m => ?_⟩
      · rw [put_eq,plus_support]
        apply union_subset (h.1.trans (subset_insert ..))
        by_cases w : n = 0
        · simp [w,step]
        rw [step_support (Nat.pos_of_ne_zero w)]
        exact singleton_subset_iff.mpr (mem_insert_self ..)
      · rcases List.mem_cons.mp m with rfl|u
        · rwa [put_at l]
        rw [put_off (show i ≠ j from fun y => e (y.symm ▸ u))]
        exact s _ u
    · rintro ⟨q,h⟩
      refine ⟨b.erase i,⟨⟨?_,?_⟩,?_⟩,⟨b i,h _ List.mem_cons_self,?_⟩,q.2⟩
      · rw [Finsupp.support_erase]
        exact (erase_subset_erase _ q.1).trans
          (by rw [erase_insert (by simpa using e)])
      · rw [Finsupp.support_erase]; exact (card_le_card (erase_subset ..)).trans q.2
      · intro j u
        rw [Finsupp.erase_apply,ite_eq_right (show j ≠ i from fun v => e (v ▸ u))]
        exact h j (List.mem_cons_of_mem _ u)
      rw [put_eq,step,Finsupp.erase_add_single]

end Erdos1189.Span
