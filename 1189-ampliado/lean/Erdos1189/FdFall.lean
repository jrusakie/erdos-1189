import Erdos1189.FdCount

namespace Erdos1189.Fixed
open Finset Filter Grid Transport Direct Split Tiling Shell
open scoped Classical
noncomputable section

/-! A probe works on a fixed list. It reports whether that list covers
and which single deletions can cover. The second component records each probe
with multiplicity. Implementations can simply increment counters. -/
abbrev Probe := ℕ → Mask → Finset (Option ℕ)
abbrev Report := Option Mask × Multiset Mask

def charge (D : Mask) (z : Report) : Report := (z.1,D ::ₘ z.2)
def removable (D : Mask) (ans : Finset (Option ℕ)) := D.filter fun d => some d ∈ ans

def fall (f : Probe) (k : ℕ) : ℕ → Mask → Report
  | 0,D => (some D,0)
  | n+1,D =>
    let ans := f k D
    let E := removable D ans
    if none ∈ ans then
      if h : E.Nonempty then charge D (fall f k n (D.erase (E.min' h)))
      else (some D,{D})
    else (none,{D})

variable {k n : ℕ} {D A : Mask} {f : Probe}

theorem fall_size (f : Probe) (k n : ℕ) (D : Mask) : (fall f k n D).2.card ≤ n := by
  induction n generalizing D with
  | zero => simp [fall]
  | succ n ih =>
    simp only [fall]
    split
    · split
      · simp only [charge,Multiset.card_cons]
        exact Nat.succ_le_succ (ih _)
      · simp
    · simp

theorem fall_inside (h : A ∈ (fall f k n D).2) : A ⊆ D := by
  induction n generalizing D with
  | zero => simp [fall] at h
  | succ n ih =>
    simp only [fall] at h
    split at h
    · split at h
      · rcases Multiset.mem_cons.mp h with e|m
        · exact e.le
        · exact (ih m).trans (erase_subset ..)
      · exact (Multiset.mem_singleton.mp h).le
    · exact (Multiset.mem_singleton.mp h).le

theorem fall_spec (t : FixedTest f) (v : ∀ i ∈ D, 1 < i)
    (e : D.card+1 = k+n) (w : n = 0 → IsCoveringSet D) :
    ((fall f k n D).1 = none ↔ ¬ IsCoveringSet D) ∧
    ∀ A, (fall f k n D).1 = some A →
      A ⊆ D ∧ IsCoveringSet A ∧ (k ≤ A.card → IsIrreducibleCoveringSet A) := by
  induction n generalizing D with
  | zero =>
    simp only [fall]
    constructor
    · exact iff_of_false (by simp) (not_not.mpr (w rfl))
    · intro A h
      obtain rfl := Option.some.inj h
      exact ⟨Subset.rfl,w rfl,fun _ => by omega⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := t k D v
    simp only [fall]
    split
    next y =>
      have c := a.mp y
      split
      next u =>
        let d := (removable D (f k D)).min' u
        obtain ⟨m,h⟩ := mem_filter.mp (min'_mem _ u)
        have g : IsCoveringSet (D.erase d) := ((b d).mp h).2
        obtain ⟨s,o⟩ := ih g.1 (by rw [card_erase_of_mem m]; have := card_pos.mpr ⟨_,m⟩; omega)
          (fun _ => g)
        exact ⟨iff_of_false (fun l => s.mp l g) (not_not.mpr c),
          fun A r => ⟨(o A r).1.trans (erase_subset ..),(o A r).2⟩⟩
      next u =>
        refine ⟨iff_of_false (by simp) (not_not.mpr c),?_⟩
        intro A h
        obtain rfl := Option.some.inj h
        exact ⟨Subset.rfl,c,fun _ => irreducible_iff_deletions.mpr
          ⟨c,fun i m g => u ⟨i,mem_filter.mpr ⟨m,(b i).mpr ⟨m,g⟩⟩⟩⟩⟩
    next y =>
      simp [mt a.mpr y]

end
end Erdos1189.Fixed
