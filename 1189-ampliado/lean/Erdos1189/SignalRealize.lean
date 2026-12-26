import Erdos1189.SignalRule
namespace Erdos1189.Indicator
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}
open Tape
variable {F G : ℕ → Index → ℚ}

/-! Completeness, including the zero slice and all empty alphabets
of sites. No choice of a first winning support is used. -/

def sliced (U : Mask) (g : Index → ℚ) (j : ℕ) (e : Index) :=
  if error U j e = 0 then g e else 0

def lost (U : Mask) (r : ℕ) (w : Index → ℚ) (a : ℚ) (j : ℕ) (e : Index) :=
  debt r w a e / error U j e

theorem unique (v : ∀ i ∈ U, 1 < i) (h : error U i e = 0) (t : error U j e = 0) : i = j :=
  Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (period_ne v))
    ((error_zero.mp h).symm.trans (error_zero.mp t))

theorem sliced_on (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (s : S ⊆ u.toFinset) (t : S.card ≤ k) (g : Index → ℚ) (l : e ∈ ledger S k k) :
    signal S k (sliced u.toFinset g) e = g e := by
  obtain ⟨y,j,n,z⟩ := (index_iff d v s t (rectangle d s l)).mp l
  rw [signal,ite_eq_left y,sum_eq_single_of_mem j n]
  · rw [sliced,ite_eq_left z]
  intro i _ q
  exact ite_eq_right (fun h => q (unique v h z))

theorem sliced_left (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (s : S ⊆ u.toFinset) (t : S.card ≤ k) (l : relation S k k g) :
    left u S k (sliced u.toFinset g) := by
  constructor
  · intro j _ e _ _
    unfold sliced
    split
    next y => rw [y,zero_mul]
    exact mul_zero _
  refine (forward_iff (k:=k) d s ?_).mpr ?_
  · intro e b h
    rw [signal]
    split
    next y =>
      apply sum_eq_zero
      exact fun j n => ite_eq_right
        (fun z => h ((index_iff d v s t b).mpr ⟨y,j,n,z⟩))
    rfl
  refine Eq.trans (sum_congr rfl ?_) l
  intro e h
  rw [sliced_on d v s t g h]

theorem lost_right (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (s : S ⊆ u.toFinset) (t : S.card ≤ k) (l : paid S k r w (1-a)) :
    right u S k r w (lost u.toFinset r w a) a := by
  intro j n e b y
  by_cases z : error u.toFinset j e = 0
  · rw [z,zero_mul,debt,l e ((index_iff d v s t b).mpr ⟨y,j,n,z⟩),sub_self]
  exact (mul_div_cancel₀ _ z).symm

theorem complete (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (s : S ⊆ u.toFinset) (t : S.card ≤ k) (h : k ≤ r) :
    ∃ F w G, checked u S k r F w G := by
  obtain ⟨g,w,f,q⟩ := available (fun i z => v i (s z)) t h
  refine ⟨_,w,lost u.toFinset r w (g 0),sliced_left d v s t f,?_⟩
  rw [sliced_on d v s t g (origin_mem S k k)]
  exact lost_right d v s t q

end
end Erdos1189.Indicator
