import Erdos1189.Represent
/-! An order of all coordinates with the running Hall inequalities. -/
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R : Finset I} {j : J} {s : ℕ}
variable {d b h c k : ℕ} {a : I → J → ℕ} {i : I} {x : J → ℕ}

variable {L : List J} {P Q : ℕ → Finset I} {n : ℕ}

def seen (L : List J) (n : ℕ) := (L.take n).toFinset

def prior (P : ℕ → Finset I) (n : ℕ) := (range n).biUnion P

def available (S : I → Finset J) (U : Finset J) (A : Finset I)
    (L : List J) (P : ℕ → Finset I) (n : ℕ) :=
  prior P n ∪ inside S A U (seen L n)

def Timeline (D : J → Finset ℕ) (S : I → Finset J) (U : Finset J) (A : Finset I)
    (d s b c h : ℕ) (L : List J) (P Q : ℕ → Finset I) :=
  L.Nodup ∧ L.toFinset ⊆ U ∧ ∀ (n : ℕ) (t : n < L.length), Q n ⊆ A ∧
    Batch D (live S (U \ seen L n)) (Q n) d s b c h L[n] (P n) ∧
    Stage D S U A (seen L (n+1)) (available S U A L P (n+1))

theorem seen_add (t : n < L.length) :
    seen L (n+1) = insert L[n] (seen L n) := by
  rw [seen,List.take_add_one,List.getElem?_eq_getElem t,seen]
  ext i
  simp only [Option.toList_some,List.mem_toFinset,List.mem_append,List.mem_singleton,mem_insert,or_comm]

theorem seen_end (L : List J) : seen L L.length = L.toFinset := by
  simp [seen]

theorem seen_last (L : List J) (j : J) :
    seen (L ++ [j]) (L.length+1) = insert j L.toFinset := by
  rw [←show (L ++ [j]).length = L.length + 1 from by simp,seen_end]
  ext i
  simp

theorem seen_mono {l : ℕ} (e : n ≤ l) : seen L n ⊆ seen L l := by
  intro j u
  obtain ⟨i,m,v⟩ := List.mem_take_iff_getElem.mp (List.mem_toFinset.mp u)
  exact List.mem_toFinset.mpr (List.mem_take_iff_getElem.mpr ⟨i,by omega,v⟩)

theorem prior_add (P : ℕ → Finset I) (n : ℕ) : prior P (n+1) = P n ∪ prior P n := by
  rw [prior,range_add_one,biUnion_insert,prior]

theorem prior_update (e : n ≤ L.length) (P : ℕ → Finset I) (R : Finset I) :
    prior (Function.update P L.length R) n = prior P n := by
  refine biUnion_congr rfl fun i m => ?_
  exact Function.update_of_ne (ne_of_lt ((mem_range.mp m).trans_le e)) _ _

theorem available_last (L : List J) (P : ℕ → Finset I) (j : J) (R : Finset I) :
    available S U A (L ++ [j]) (Function.update P L.length R) (L.length+1) =
      (available S U A L P L.length ∪ R) ∪ inside S A U (insert j L.toFinset) := by
  rw [available,prior_add,prior_update le_rfl,Function.update_self,seen_last,available,seen_end]
  have t : inside S A U L.toFinset ⊆ inside S A U (insert j L.toFinset) :=
    fun i m => member_inside.mpr
      ⟨(member_inside.mp m).1,fun j g u => mem_insert_of_mem ((member_inside.mp m).2 j g u)⟩
  ext i
  simp only [mem_union]
  grind

theorem current (y : Timeline D S U A d s b c h L P Q) :
    Stage D S U A L.toFinset (available S U A L P L.length) := by
  rw [←seen_end L]
  rcases Nat.eq_zero_or_pos L.length with e | e
  · rw [e]
    simpa [available,prior,seen] using initial D S U A
  · have u := (y.2.2 (L.length-1) (by omega)).2.2
    rwa [Nat.sub_add_cancel e] at u


theorem timeline_append (y : Timeline D S U A d s b c h L P Q) (m : j ∈ U \ L.toFinset)
    (u : B ⊆ A) (q : Batch D (live S (U \ L.toFinset)) B d s b c h j R)
    (p : Stage D S U A (insert j L.toFinset)
      ((available S U A L P L.length ∪ R) ∪ inside S A U (insert j L.toFinset))) :
    Timeline D S U A d s b c h (L ++ [j]) (Function.update P L.length R)
      (Function.update Q L.length B) := by
  obtain ⟨l,e⟩ := mem_sdiff.mp m
  have g : j ∉ L := fun r => e (List.mem_toFinset.mpr r)
  refine ⟨List.nodup_append.mpr ⟨y.1,by simp,?_⟩,?_,fun n t => ?_⟩
  · intro a b d f eq
    simp only [List.mem_singleton] at f
    exact g (eq.trans f ▸ b)
  · intro a b
    have r := List.mem_append.mp (List.mem_toFinset.mp b)
    exact r.elim (fun o => y.2.1 (List.mem_toFinset.mpr o))
      fun o => (List.mem_singleton.mp o).symm ▸ l
  · have l : n < L.length + 1 := by simpa using t
    rcases (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l)) with a | rfl
    · have eq (z : ℕ) (u : z ≤ L.length) :
          seen (L ++ [j]) z = seen L z := by rw [seen,List.take_append_of_le_length u,seen]
      have o : available S U A (L ++ [j]) (Function.update P L.length R) (n+1) =
           available S U A L P (n+1) := by
        rw [available,prior_update (show n+1 ≤ L.length from a),eq _ a,available]
      rw [Function.update_of_ne a.ne,Function.update_of_ne a.ne,List.getElem_append_left a,
        eq _ a.le,eq _ a,o]
      exact y.2.2 n a
    · rw [Function.update_self,Function.update_self,List.getElem_append_right le_rfl,
        seen_last,available_last]
      have z : seen (L ++ [j]) L.length = L.toFinset := by
        rw [seen,List.take_append_of_le_length le_rfl,List.take_length]
      rw [z]
      simpa using And.intro u (And.intro q p)

theorem timeline_exists [Fintype J] (w : Core D S U A) (q : Active S A U)
    (v : ∀ i, (D i).Nonempty) (p : Scales k d s b c h) (e : A.card ≤ k) :
    ∃ L P Q, Timeline D S U A d s b c h L P Q ∧ L.toFinset = U := by
  have f (n : ℕ) (z : n ≤ U.card) :
      ∃ L P Q, Timeline D S U A d s b c h L P Q ∧ L.length = n := by
    induction n with
    | zero => exact ⟨[],fun _ => ∅,fun _ => ∅,by simp [Timeline]⟩
    | succ n ih =>
      obtain ⟨L,P,Q,y,a⟩ := ih (by omega)
      have t : ¬ U ⊆ L.toFinset := by
        intro u
        have := card_le_card u
        rw [List.toFinset_card_of_nodup y.1,a] at this
        omega
      obtain ⟨j,m,B,x,R,l,g⟩ := next_stage w q v p e (current y) t
      exact ⟨_,_,_,timeline_append y m x l g,by simp [a]⟩
  obtain ⟨L,P,Q,y,z⟩ := f _ le_rfl
  exact ⟨_,_,_,y,eq_of_subset_of_card_le y.2.1
    (by rw [List.toFinset_card_of_nodup y.1,z])⟩

end
end Erdos1189.Incidence
