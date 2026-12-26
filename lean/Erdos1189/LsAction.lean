import Erdos1189.FmCount
import Erdos1189.PeriodScale

/-! No injectivity of the point map is required. Each congruence
in the list must be preserved on all points. -/
namespace Erdos1189.Sieved.Meter.Symmetry
open Finset Grid Fixed
open scoped Classical
noncomputable section

def Action (D : Mask) (f : ℕ → ℕ) : Prop :=
  ∀ d ∈ D, ∀ x y, x ≡ y [MOD d] → f x ≡ f y [MOD d]

def Moves (D : Mask) (a b : Grid.Choice) : Prop :=
  ∃ f : ℕ → ℕ, Action D f ∧ ∀ d ∈ D, f (a d) ≡ b d [MOD d]

variable {D : Mask} {d e X : ℕ} {a b : Grid.Choice}

/-- Agreement of images at a digit propagates through the gcd,
including when that gcd is not one of the labels. -/
theorem propagated {α : Type} {q : ℕ → α} (I : Mask)
    (h : ∀ i ∈ I, ∀ x y, x ≡ y [MOD i] → q x = q y) :
    ∀ x y, x ≡ y [MOD I.gcd id] → q x = q y := by
  induction I using Finset.induction_on with
  | empty =>
    intro x y g
    simp only [gcd_empty,Nat.ModEq,Nat.mod_zero] at g
    exact congrArg q g
  | insert i I _ ih =>
    intro x y g
    rw [gcd_insert] at g
    change x ≡ y [MOD i.gcd (I.gcd id)] at g
    obtain ⟨z,u,v⟩ := Nat.chineseRemainder' g
    exact (h i (mem_insert_self ..) z x u).symm.trans
      (ih (fun d m => h d (mem_insert_of_mem m)) z y v)

def users (D : Mask) (j : Place (period D)) :=
  D.filter fun d => j ∈ support (period D) d

def index (X : ℕ) (I : Mask) (a : Grid.Choice) (d : ℕ) :=
  let g := I.gcd id
  if g ≤ Nat.sqrt X then a d % g else d/g-1

theorem index_lt {I : Mask} (m : d ∈ I) (p : 0 < d) (t : d ≤ X) (a : Grid.Choice) :
    index X I a d < Nat.sqrt X := by
  let g := I.gcd id
  have v : g ∣ d := gcd_dvd m
  have l := Nat.le_of_dvd p v
  have u : 0 < g := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero p.ne' v)
  have f : 0 < d/g := Nat.div_pos l u
  unfold index
  dsimp only
  split
  next h => exact (Nat.mod_lt _ u).trans_le h
  next h =>
    have r : d/g < Nat.sqrt X+1 :=
      (Nat.div_lt_iff_lt_mul u).mpr
        (t.trans_lt ((Nat.lt_succ_sqrt' X).trans_le (by
          rw [sq]
          exact Nat.mul_le_mul_left _ (Nat.lt_of_not_ge h))))
    change d/g - 1 < Nat.sqrt X
    omega

theorem index_match {I : Mask} (p : ∀ d ∈ I, 0 < d)
    (u : d ∈ I) (v : e ∈ I) (eq : index X I a d = index X I a e) :
    a d ≡ a e [MOD I.gcd id] := by
  let g := I.gcd id
  have m : g ∣ d := gcd_dvd u
  have n : g ∣ e := gcd_dvd v
  have w : 0 < g := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (p d u).ne' m)
  simp only [index] at eq
  split at eq
  · exact eq
  · have x := Nat.div_pos (Nat.le_of_dvd (p d u) m) w
    have y := Nat.div_pos (Nat.le_of_dvd (p e v) n) w
    change d/g-1 = e/g-1 at eq
    have t : d/g = e/g := by omega
    have r : d = e := by
      calc
        _ = d/g*g := (Nat.div_mul_cancel m).symm
        _ = e/g*g := by rw [t]
        _ = _ := Nat.div_mul_cancel n
    rw [r]

theorem same_digit (v : ∀ x ∈ D, 1 < x) (t : Moves D a b) {j : Place (period D)}
    (m : d ∈ users D j) (n : e ∈ users D j)
    (eq : index X (users D j) a d = index X (users D j) a e) :
    encode (period D) (b d) j = encode (period D) (b e) j := by
  obtain ⟨f,w,r⟩ := t
  have h := period_ne v
  have prop := propagated (q:=fun x => encode (period D) (f x) j) (users D j) (by
    intro i hi x y xy
    obtain ⟨a1,a2⟩ := mem_filter.mp hi
    exact (modEq_iff_digits h (divides_period a1) _ _).mp (w i a1 x y xy) j a2)
  have e1 (i) (hi : i ∈ users D j) :
      encode (period D) (f (a i)) j = encode (period D) (b i) j := by
    obtain ⟨a1,a2⟩ := mem_filter.mp hi
    exact (modEq_iff_digits h (divides_period a1) _ _).mp (r i a1) j a2
  exact (e1 d m).symm.trans ((prop _ _ (index_match
    (fun i l => Nat.zero_lt_one.trans (v i (mem_filter.mp l).1)) m n eq)).trans (e1 e n))

end
end Erdos1189.Sieved.Meter.Symmetry
