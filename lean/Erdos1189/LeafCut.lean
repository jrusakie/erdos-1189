import Erdos1189.Arithmetic
/-! An obstruction by counting on either side of a rectangle.
The instance is from the earlier project notes, Camino, period 72. -/
namespace Erdos1189.Camino
open Finset
variable {x y d k p n s : ℕ} {a : ℕ → ℕ} {U X Y : Finset ℕ}

def group : Finset ℕ := {3,4,6,8,9,12,18,24,36,72}

theorem valid : ∀ i ∈ group, 1 < i := by decide
theorem interval : period group = 72 := by decide

def matchAt (a : ℕ → ℕ) (n i d : ℕ) :=
  i % (Nat.gcd d n) = a d % (Nat.gcd d n)

theorem project (h : x % d = a d) (w : x % n = y % n) : matchAt a n y d := by
  let l := Nat.gcd_dvd_left d n
  let r := Nat.gcd_dvd_right d n
  unfold matchAt
  rw [← h,Nat.mod_mod_of_dvd _ l,← Nat.mod_mod_of_dvd y r,←w,Nat.mod_mod_of_dvd _ r]

def Covers (a : ℕ → ℕ) := ∀ i j, ∃ d ∈ group, matchAt a 8 i d ∧ matchAt a 9 j d

theorem rectangles (h : IsCoveringSet group) : ∃ a, Covers a := by
  have t := (Grid.period_iff valid Subset.rfl).mpr h
  rw [interval] at t
  obtain ⟨a,_,s⟩ := t
  refine ⟨a,fun i j => ?_⟩
  let z := (9*i + 64*j)%72
  obtain ⟨d,m,e⟩ := s z (mem_range.mpr (Nat.mod_lt _ (by decide)))
  exact ⟨d,m,project e (by dsimp [z]; omega),project e (by dsimp [z]; omega)⟩

def gate (a : ℕ → ℕ) (s d : ℕ) : ℕ := if 2 ∣ d then if a d%2 = s then 1 else 0 else 1

theorem opened (e : matchAt a 8 x d) (h : x%2 = s) : gate a s d = 1 := by
  by_cases t : 2 ∣ d
  · have u : 2 ∣ d.gcd 8 := Nat.dvd_gcd t (by decide)
    have w : a d % 2 = s := by
      unfold matchAt at e
      rw [← Nat.mod_mod_of_dvd _ u,←e,Nat.mod_mod_of_dvd _ u,h]
    simp [gate,t,w]
  simp [gate,t]

def reach (a : ℕ → ℕ) (s n d : ℕ) :=
  (range n).filter fun z => gate a s d = 1 ∧ z % d.gcd n = a d % d.gcd n

def pay (a : ℕ → ℕ) (s n d : ℕ) := n / d.gcd n * gate a s d

theorem bound (a : ℕ → ℕ) (s n d : ℕ) : (reach a s n d).card ≤ pay a s n d := by
  by_cases t : gate a s d = 1
  · rw [pay,t,mul_one,←card_range (n/d.gcd n)]
    apply card_le_card_of_injOn (fun i => i/(d.gcd n))
    · intro i h
      apply mem_range.mpr
      exact Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right d n)]
        exact mem_range.mp (mem_filter.mp h).1)
    intro i f j g r
    dsimp only at r
    have e := (mem_filter.mp f).2.2.trans (mem_filter.mp g).2.2.symm
    rw [← Nat.mod_add_div i (d.gcd n),e,r,Nat.mod_add_div]
  simp [reach,t]

theorem bound_all (a : ℕ → ℕ) (s n : ℕ) (T : Finset ℕ) :
    (T.biUnion (reach a s n)).card ≤ ∑ d ∈ T, pay a s n d :=
  card_biUnion_le.trans (sum_le_sum fun d _ => bound a s n d)

theorem either (h : Covers a) (l : s < 2) (u : group ⊆ X ∪ Y) :
    4 ≤ ∑ d ∈ X, pay a s 8 d ∨ 9 ≤ ∑ d ∈ Y, pay a s 9 d := by
  let H := (range 8).filter fun i => i%2 = s
  have size : H.card = 4 := by
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl <;> decide
  by_cases t : H ⊆ X.biUnion (reach a s 8)
  · exact Or.inl (size ▸ (card_le_card t).trans (bound_all a s 8 X))
  obtain ⟨i,m,v⟩ := not_subset.mp t
  have u₁ : range 9 ⊆ Y.biUnion (reach a s 9) := by
    intro j n
    obtain ⟨d,g,b,r⟩ := h i j
    have z := opened b (mem_filter.mp m).2
    rcases mem_union.mp (u g) with q|q
    · exact (v (mem_biUnion.mpr ⟨d,q,mem_filter.mpr ⟨(mem_filter.mp m).1,z,b⟩⟩)).elim
    exact mem_biUnion.mpr ⟨d,q,mem_filter.mpr ⟨n,z,r⟩⟩
  exact Or.inr (by simpa only [card_range] using (card_le_card u₁).trans (bound_all a s 9 Y))

end Erdos1189.Camino
