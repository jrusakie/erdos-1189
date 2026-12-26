import Erdos1189.TapeLaw
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}

/-! Specialize the policy. One nonzero value now supplies attainment. -/

variable {R : QuotientTable k} {w q : Quote k}

def rule (k x : ℕ) (A C : Mask) :=
  (C.card < k ∧ ¬ C ⊆ A) ∨ (C.card = k ∧ x ∈ C)

theorem bounded (k x : ℕ) (A C : Mask) (g : rule k x A C) : C.card ≤ k := by
  rcases g with h|h
  · exact h.1.le
  exact h.1.le

def result (k x : ℕ) (A : Mask) :=
  A.card = k ∧ IsGreatest (↑A : Set ℕ) x ∧ IsIrreducibleCoveringSet A ∧ IsLeast (largestModulus k) x

theorem sufficient (h : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup)
    (s : A ⊆ u.toFinset) (f : A.card = k)
    (a : equations u r (rule k x A) w q R) (n : visible u r (rule k x A) R A) :
    result k x A := by
  obtain ⟨e,m,l,y⟩ := n
  obtain ⟨C,j,b,c⟩ := contributor d (fun i z => proper k x i (v ▸ List.mem_toFinset.mpr z))
    (bounded k x A) a.1 m y
  have t := j.trans l
  obtain ⟨g,i⟩ := b.resolve_left (fun f => f.2 t)
  have o := eq_of_subset_of_card_le t (f.trans g.symm).le
  subst C
  have u' : IsIrreducibleCoveringSet A := by
    refine ⟨c,fun T l q => ?_⟩
    obtain ⟨J,g,b⟩ := reduce_to_irreducible q
    have e := (card_le_card g).trans_lt ((card_lt_card l).trans_eq f)
    rcases obeys h v d (bounded k x A) a (g.trans (l.1.trans s)) e.le b with y|y
    · exact y.2 (g.trans l.1)
    exact e.ne y.1
  have x' : IsGreatest (↑A : Set ℕ) x := by
    refine ⟨i,fun i m => ?_⟩
    exact (mem_Icc.mp (mem_filter.mp (show i ∈ stock k x from v ▸ s m)).1).2
  refine ⟨f,x',u',⟨A,u',f,x'⟩,?_⟩
  rintro j ⟨D,g,b,t⟩
  by_contra! r
  have z : D ⊆ u.toFinset := by
    rw [v]
    exact present g b.le (fun i m => (t.2 m).trans r.le)
  rcases obeys h v d (bounded k x A) a z b.le g with c|c
  · exact b.not_lt c.1
  exact r.not_ge (t.2 c.2)

theorem necessary (h : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup)
    (z : result k x A) :
    A ⊆ u.toFinset ∧ A.card = k ∧
    ∃ w q : Quote k, ∃ R, equations u (k+1) (rule k x A) w q R ∧
      visible u (k+1) (rule k x A) R A := by
  obtain ⟨f,y,g,l⟩ := z
  have p : policy u.toFinset k (rule k x A) := by
    intro C t b c
    rcases b.eq_or_lt with e|e
    · right
      have j := Transport.Direct.at_height c.1.nonempty
      have a := l.2 (show Transport.Direct.height C ∈ largestModulus k from ⟨C,c,e,j⟩)
      have s : Transport.Direct.height C ∈ stock k x := v ▸ t j.1
      exact ⟨e,(le_antisymm a (mem_Icc.mp (mem_filter.mp s).1).2).symm ▸ j.1⟩
    left
    exact ⟨e,fun q => g.2 _ ⟨q,fun a => (e.trans_eq f.symm).not_ge (card_le_card a)⟩ c.1⟩
  have j : A ⊆ u.toFinset := by rw [v]; exact present g f.le (fun _ m => y.2 m)
  obtain ⟨w,q,R,b⟩ := guaranteed h v d p
  exact ⟨j,f,w,q,R,b,detects h v d b.2 j f.le g.1⟩

end
end Erdos1189.Tape
