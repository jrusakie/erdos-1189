import Erdos1189.ProofPair

/-! The value is obtained by threshold tests alone. Neither a catalogue
of short certificates nor an analytic cut-off constant is supplied. -/
namespace Erdos1189.Transport
open Finset Grid
variable {k x n l f : ℕ}

def sees (k x : ℕ) := (result k x).found.isSome

theorem sees_iff (h : IsLeast (largestModulus k) n) :
    sees k x = true ↔ n ≤ x := by
  rw [sees,learnHit_iff]
  exact ⟨fun ⟨_,m,b⟩ => (h.2 m).trans b,fun t => ⟨_,h.1,t⟩⟩

def expand (k : ℕ) : ℕ → ℕ → Option ℕ
  | 0,x => if sees k x then some x else none
  | f+1,x => if sees k x then some x else expand k f (x*2)

theorem expand_ok (h : IsLeast (largestModulus k) n)
    (lo : x < 2*n) (hi : n ≤ x*2^f) :
    ∃ b, expand k f x = some b ∧ n ≤ b ∧ b < 2*n := by
  induction f generalizing x with
  | zero =>
    simp only [pow_zero,mul_one] at hi
    rw [expand,ite_eq_left ((sees_iff h).mpr hi)]
    exact ⟨_,rfl,hi,lo⟩
  | succ f ih =>
    rw [expand]
    split
    · exact ⟨_,rfl,(sees_iff h).mp ‹_›,lo⟩
    · rename_i no
      have := mt (sees_iff h).mpr no
      rw [pow_succ',←Nat.mul_assoc] at hi
      exact ih (by omega) hi

def bisect (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,l,_ => l
  | f+1,l,x =>
    if x ≤ l then l
    else
      let m := (x+l)/2
      if sees k m then bisect k f l m
      else bisect k f (m+1) x

theorem bisect_ok (h : IsLeast (largestModulus k) n)
    (lo : l ≤ n) (hi : n ≤ x) (t : x-l < 2^f) :
    bisect k f l x = n := by
  induction f generalizing l x with
  | zero => rw [bisect]; simp only [pow_zero] at t; omega
  | succ f ih =>
    rw [pow_succ] at t
    rw [bisect]
    split
    · omega
    · dsimp only
      split
      · exact ih lo ((sees_iff h).mp ‹_›) (by omega)
      · rename_i no
        have := mt (sees_iff h).mpr no
        exact ih (by omega) hi (by omega)

def hunt (k : ℕ) : Option ℕ :=
  if 5 ≤ k then
    (expand k k (k+1)).map fun b => bisect k (Nat.log 2 b+1) (k+1) b
  else none

theorem hunt_of_least (h : IsLeast (largestModulus k) n) : hunt k = some n := by
  have b := size_lower h.1
  have cap := (largest_le h.1).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le k 1)).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)))
  obtain ⟨x,e,a,_⟩ := expand_ok h (by omega : k+1 < 2*n) cap
  have hk : 5 ≤ k := by
    obtain ⟨A,i,c,_⟩ := h.1
    exact (admissible_size k).mp ⟨A,i,c⟩
  rw [hunt,ite_eq_left hk,e,Option.map_some]
  exact congrArg some (bisect_ok h b a ((Nat.sub_le x _).trans_lt
    (Nat.lt_pow_succ_log_self (by decide) x)))

theorem hunt_exact (hk : 5 ≤ k) :
    ∃ n, hunt k = some n ∧ IsLeast (largestModulus k) n := by
  classical
  have e : ∃ n, n ∈ largestModulus k := ⟨_,(sharp_maximum k hk).1⟩
  have h : IsLeast (largestModulus k) (Nat.find e) := ⟨Nat.find_spec e,fun _ m => Nat.find_min' e m⟩
  exact ⟨_,hunt_of_least h,h⟩

theorem hunt_none : hunt k = none ↔ k < 5 := by
  constructor
  · intro l
    by_contra! h
    obtain ⟨_,q,_⟩ := hunt_exact h
    rw [q] at l
    contradiction
  · exact fun h => ite_eq_right h.not_ge

theorem hunt_eq (k : ℕ) : hunt k = Grid.minimum k := by
  by_cases h : 5 ≤ k
  · obtain ⟨n,e,l⟩ := Grid.minimum_exact h
    exact (hunt_of_least l).trans e.symm
  · exact (hunt_none.mpr (by omega)).trans (Grid.minimum_none.mpr (by omega)).symm

end Erdos1189.Transport
