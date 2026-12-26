import Erdos1189.BuildCertify
namespace Erdos1189.Synthesis
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}
open Tape Erdos1189.Indicator Erdos1189.Krylov
variable {F G : ℕ → Index → ℚ}
open Erdos1189.Register
variable {X Y V R : Device} {P₀ Q₀ : Readout}

/-! Only three projections are necessary in the evaluation itself.
The interpolation and explicit certificate arrays may be omitted. -/

def accept (u : List ℕ) (k : ℕ) :=
  plus (fixed 1) (minus (normalized u (result u k).1).1)

def readout (u : List ℕ) (k : ℕ) :=
  let M := accept u k
  (divide u (change u M) M).1

theorem agree (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (s : S ⊆ u.toFinset) (k : ℕ) :
    score (accept u k) u (bits S) = score (answer k (make u k)) u (bits S) := by
  rw [accept,plus_score,fixed_score d,minus_score,answer,constantAt_score,
    sumOf_score (by simp),make,combined d v (split d s k) (origin d _)]
  linear_combination (normalized_at d s (result u k).1).1

theorem accepts (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (s : S ⊆ u.toFinset) (t : S.card ≤ k) :
    score (accept u k) u (bits S) = bit S :=
  (agree d v s k).trans (measured d v s t (satisfies d v k))

theorem erasures (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (s : S ⊆ u.toFinset) (t : S.card ≤ k) :
    score (change u (accept u k)) u (bits S) = drops S := by
  rw [change_score d s]
  exact sum_congr rfl fun i _ => accepts d v ((erase_subset i S).trans s)
    ((card_le_card (erase_subset i S)).trans t)

theorem read (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (s : S ⊆ u.toFinset) (t : S.card ≤ k) :
    score (readout u k) u (bits S) = if IsIrreducibleCoveringSet S then 1 else 0 := by
  obtain ⟨b,y⟩ := divided d s (change u (accept u k)) (accept u k)
  rw [accepts d v s t,erasures d v s t] at b
  rw [erasures d v s t] at y
  by_cases z : drops S = 0
  · rw [z,zero_mul,add_zero] at b
    simpa [readout,bit,irreducible_iff_deletions,←drop_zero,z] using b.symm
  simpa [readout,irreducible_iff_deletions,←drop_zero,z] using
    (mul_eq_zero.mp y).resolve_left z

theorem same (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (t : j ≤ k) (w : ℕ → ℕ → ℚ) :
    sumAt u j (readout u k) w = sumAt u j (reveal u k (make u k) (remove u k)) w := by
  rw [at_degree d,at_degree d]
  apply sum_congr rfl
  intro S m
  obtain ⟨s,a⟩ := mem_powersetCard.mp m
  rw [read d v s (a.le.trans t),Indicator.exact d v s (a.le.trans t) (builds d v k)]

theorem count (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i) (t : j ≤ k) (y : x ≤ n)
    (c : Profile.core k n ⊆ u.toFinset) :
    limit u (readout u k) j x = RankGap.mass j x :=
  (same d v t (restrictTo (range (x+1)))).trans (counted d v (builds d v k) t y c)

theorem witness (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i) (t : j ≤ k)
    (c : Profile.core k x ⊆ u.toFinset) (y : 0 < limit u (readout u k) j x) :
    let A := pick u j (readout u k)
    IsIrreducibleCoveringSet A ∧ A.card = j ∧ Transport.Direct.height A ≤ x ∧
      IsLeast (largestModulus j) (Transport.Direct.height A) := by
  have g : subtotal u (readout u k) j =
      subtotal u (reveal u k (make u k) (remove u k)) j :=
    funext fun D => same d v t (restrictTo D)
  have f : pick u j (readout u k) = pick u j (reveal u k (make u k) (remove u k)) := by
    simp only [Indicator.pick,g]
  rw [f]
  rw [limit,g] at y
  exact recover d v (builds d v k) t c y

end
end Erdos1189.Synthesis
