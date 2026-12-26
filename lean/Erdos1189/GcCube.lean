import Erdos1189.FqResult

namespace Erdos1189.Fixed.Gc
open Finset Grid
open scoped Classical

/-! Enumerate a finite product by passing each assignment to a
continuation. No table of functions or decidable equality on them
is needed. The only unions in the implementation are on flags. -/

abbrev Votes := Finset (Option ℕ)

variable {α : Type} [DecidableEq α]

def choose (A : α → Mask) (pay : (α → ℕ) → Votes) :
    List α → (α → ℕ) → Votes
  | [],a => pay a
  | i::is,a => (A i).biUnion fun u =>
    choose A pay is (Function.update a i u)

variable {o : Option ℕ} {a : α → ℕ} {ds : List α} {A : α → Mask}
    {pay : (α → ℕ) → Votes}

theorem mem_choose (nd : ds.Nodup) :
    o ∈ choose A pay ds a ↔
      ∃ b, (∀ i ∈ ds, b i ∈ A i) ∧ (∀ i ∉ ds, b i = a i) ∧ o ∈ pay b := by
  induction ds generalizing a with
  | nil =>
    simp only [choose,List.not_mem_nil,not_false_eq_true,forall_true_left,
      IsEmpty.forall_iff,implies_true,true_and]
    exact ⟨fun h => ⟨a,fun _ => rfl,h⟩,fun ⟨b,e,h⟩ => (funext e : b = a) ▸ h⟩
  | cons i ds ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    rw [choose,mem_biUnion]
    constructor
    · rintro ⟨u,h,s⟩
      obtain ⟨b,v,e,t⟩ := (ih nd).mp s
      refine ⟨b,?_,?_,t⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|g
        · rw [e _ out,Function.update_self]
          exact h
        exact v _ g
      intro j hj
      have l := not_or.mp (mt List.mem_cons.mpr hj)
      rw [e _ l.2,Function.update_of_ne l.1]
    · rintro ⟨b,v,e,t⟩
      refine ⟨b i,v i List.mem_cons_self,(ih nd).mpr
        ⟨b,fun j m => v j (List.mem_cons_of_mem _ m),?_,t⟩⟩
      intro j hj
      by_cases ji : j = i
      · subst j
        rw [Function.update_self]
      rw [Function.update_of_ne ji]
      exact e _ (by simp [ji,hj])

theorem choose_eq (nd : ds.Nodup) :
    choose A pay ds (fun _ => 0) = (cube ds.toFinset A).biUnion pay := by
  ext o
  rw [mem_choose nd,mem_biUnion]
  simp only [← List.mem_toFinset (l:=ds)]
  constructor
  · rintro ⟨b,v,e,t⟩
    refine ⟨b,?_,t⟩
    have g : narrow ds.toFinset b = b := by
      funext i
      by_cases m : i ∈ ds.toFinset
      · exact narrow_on b m
      exact (Fm.cube_zero (narrow_mem v) m).trans (e i m).symm
    rw [← g]
    exact narrow_mem v
  · rintro ⟨b,v,t⟩
    exact ⟨b,cube_on v,fun i h => Fm.cube_zero v h,t⟩

def rows (D : Mask) (A : ℕ → Mask) (pay : Grid.Choice → Votes) :=
  choose A pay (D.sort (· ≤ ·)) (fun _ => 0)

theorem rows_eq (D : Mask) (A : ℕ → Mask) (pay : Grid.Choice → Votes) :
    rows D A pay = (cube D A).biUnion pay := by
  rw [rows,choose_eq (sort_nodup D (· ≤ ·)),sort_toFinset]

def keys (k : ℕ) (D : Mask) (pay : (Piece → ℕ) → Votes) :=
  choose (fun i => range i.1) pay ((D.sort (· ≤ ·)).map (tag k)).dedup (fun _ => 0)

theorem keys_eq (k : ℕ) (D : Mask) (pay : (Piece → ℕ) → Votes) :
    keys k D pay = (centerKeys k D).biUnion pay := by
  rw [keys,choose_eq (List.nodup_dedup _)]
  have e : ((D.sort (· ≤ ·)).map (tag k)).dedup.toFinset = pieces k D := by
    ext i
    simp [pieces]
  rw [e,centerKeys]

end Erdos1189.Fixed.Gc
