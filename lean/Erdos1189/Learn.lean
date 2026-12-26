import Erdos1189.Listening

/-! A rule with at most (1 + |P|) 2^(sum |C|)^2 region tests,
where P is the short family actually returned on this input.
This does not charge the internal work of a region test as constant time. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C D U S T : Mask} {k x : ℕ} {P F : Collection}

structure Report where
  learned : Collection
  found : Option Mask
  tests : ℕ

def Report.add (a : Report) (b : ℕ) := { a with tests := b + a.tests }

def learn (k x : ℕ) (U : Mask) : ℕ → Collection → Report
  | 0,P => ⟨P,none,0⟩
  | f+1,P =>
    let t := (maxima U P).card
    if h : (heard k U P).Nonempty then
      let C := listen k x U P h
      if C.card = k then ⟨P,some C,t⟩
      else (learn k x U f (insert C P)).add t
    else ⟨P,none,t⟩

def TrueAnswer (k x : ℕ) (U : Mask) (P : Collection) : Option Mask → Prop
  | some A => IsIrreducibleCoveringSet A ∧ A.card = k ∧ ∀ d ∈ A, d ≤ x
  | none => blank k U P

def Correct (k x : ℕ) (U : Mask) (F P : Collection) (a : Report) :=
  P ⊆ a.learned ∧ a.learned ⊆ short k F ∧ TrueAnswer k x U a.learned a.found ∧
  a.tests ≤ ((a.learned \ P).card + 1) * volume a.learned

theorem Correct.step {a : Report} (h : Correct k x U F (insert C P) a)
    (n : C ∉ P) (t : (maxima U P).card ≤ volume P) :
    Correct k x U F P (a.add (maxima U P).card) := by
  obtain ⟨s,r,f,b⟩ := h
  have sm := (subset_insert C P).trans s
  have ne : C ∈ a.learned := s (mem_insert_self _ _)
  have e : (a.learned \ insert C P).card < (a.learned \ P).card := reduce_card ne n
  refine ⟨sm,r,f,?_⟩
  change (maxima U P).card + a.tests ≤ ((a.learned \ P).card+1)*volume a.learned
  rw [Nat.add_mul,one_mul,Nat.add_comm _ (volume a.learned)]
  exact Nat.add_le_add (t.trans (volume_le sm)) (b.trans (Nat.mul_le_mul_right _ e))

theorem learn_ok (u : U ⊆ Icc 2 x) (r : Represents k x F)
    (s : P ⊆ short k F) {f : ℕ} (big : (short k F \ P).card < f) :
    Correct k x U F P (learn k x U f P) := by
  induction f generalizing P with
  | zero => omega
  | succ f ih =>
    have t := maxima_bound u r s
    rw [learn]
    dsimp only
    split
    · rename_i h
      obtain ⟨b,n,z⟩ := listen_ok u r h
      split
      · rename_i c
        refine ⟨Subset.rfl,s,⟨r.critical b,c,(r.trim.1 _ b).2.2⟩,?_⟩
        simpa using t
      · rename_i ne
        have m := z.resolve_left ne
        have red := reduce_card m n
        exact (ih (insert_subset m s) (by omega)).step n t
    · rename_i h
      refine ⟨Subset.rfl,s,silent.mp h,?_⟩
      simpa using t

def report (k x : ℕ) (U : Mask) := learn k x U (2^x+1) ∅

theorem report_ok (u : U ⊆ Icc 2 x) (r : Represents k x F) :
    (report k x U).learned ⊆ short k F ∧
      TrueAnswer k x U (report k x U).learned (report k x U).found ∧
      (report k x U).tests ≤ ((report k x U).learned.card+1) *
        2 ^ (∑ C ∈ (report k x U).learned, C.card)^2 := by
  have sub : short k F ⊆ (Icc 2 x).powerset := by
    intro A m
    obtain ⟨w,_,v⟩ := r.trim.1 _ (mem_filter.mp m).1
    exact mem_powerset.mpr (fun d hd => mem_Icc.mpr ⟨w.1 _ hd,v _ hd⟩)
  have size := card_le_card sub
  rw [card_powerset,Nat.card_Icc] at size
  have b : (short k F \ ∅).card < 2^x+1 := by
    rw [sdiff_empty]
    exact Nat.lt_succ_of_le (size.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨_,s,h,e⟩ := learn_ok u r (empty_subset _) b
  rw [sdiff_empty] at e
  exact ⟨s,h,e.trans (Nat.mul_le_mul_left _
    (volume_cap fun _ m => r.critical (mem_filter.mp (s m)).1))⟩

end Erdos1189.Transport
