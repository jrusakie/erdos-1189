import Erdos1189.SignalArrows
namespace Erdos1189.Indicator
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}
open Tape
variable {F G : ℕ → Index → ℚ}
open Erdos1189.Register

/-! Each test is restricted to the sites and short alphabets of the
component programs. It asks for local zero proofs only. -/

structure Bundle where
  yes : ℕ → Device
  no : Device
  adjust : ℕ → Device

def tests (u : List ℕ) (k r : ℕ) (A : Bundle) :=
  (∀ j ∈ levels k k, mask u k (k+1) (times (gap u j) (A.yes j))) ∧
  cap u k k (forward (sumOf k A.yes)) ∧
  ∀ j ∈ levels k r, mask u k (r+1) (plus (owed r (sumOf k A.yes) A.no)
    (minus (times (gap u j) (A.adjust j))))

def matchAt (u : List ℕ) (S : Mask) (k r : ℕ) (A : Bundle) :=
  checked u S k r (fun j => value (A.yes j) u S)
    (value A.no u S) (fun j => value (A.adjust j) u S)

def answer (k : ℕ) (A : Bundle) := constantAt (sumOf k A.yes)

variable {Z : Bundle}

theorem residual (d : u.Nodup) (t : e.support ⊆ u.toFinset) (k r j : ℕ)
    (Z : Bundle) (S : Mask) :
    value (plus (owed r (sumOf k Z.yes) Z.no)
      (minus (times (gap u j) (Z.adjust j)))) u S e = 0 ↔
    debt r (value Z.no u S) (signal S k (fun j => value (Z.yes j) u S) 0) e =
      error u.toFinset j e * value (Z.adjust j) u S e := by
  rw [value,plus_score,←value,owed_score d t,sumOf_score (by simp),
    minus_score,times_score,← value,gap_score d t,← sub_eq_add_neg,sub_eq_zero,value]

theorem charge (d : u.Nodup) (t : e.support ⊆ u.toFinset) (j : ℕ) (Z : Bundle) (S : Mask) :
    value (times (gap u j) (Z.yes j)) u S e =
    error u.toFinset j e * value (Z.yes j) u S e := by
  rw [value,times_score,←value,gap_score d t,value]

theorem relation_at (d : u.Nodup) (m : b ∈ boxAt u k) (Z : Bundle) (S : Mask) :
    value (forward (sumOf k Z.yes)) u S b =
    ∑ e ∈ after u b, signal S k (fun j => value (Z.yes j) u S) e := by
  rw [forward_score d]
  exact sum_congr rfl fun _ n => sumOf_score ((mem_boxAt d).mp
    (((mem_after d m).mp n).1)).1 _ _ _

theorem tests_iff (d : u.Nodup) :
    tests u k r Z ↔ ∀ S ⊆ u.toFinset, S.card ≤ k → matchAt u S k r Z := by
  simp only [tests,mask_iff d,cap_iff d]
  constructor
  · rintro ⟨p,q,z⟩ S s t
    refine ⟨⟨fun j n e b y => ?_,fun b m => ?_⟩,fun j n e b y => ?_⟩
    · rw [←charge d ((mem_boxAt d).mp b).1]
      exact p j n S s t e b y
    · rw [←relation_at d m]
      exact q S s t b m
    exact (residual d ((mem_boxAt d).mp b).1 k r j Z S).mp (z j n S s t e b y)
  intro h
  refine ⟨fun j n S s t e b y => ?_,fun S s t b m => ?_,fun j n S s t e b y => ?_⟩
  · rw [charge d ((mem_boxAt d).mp b).1]
    exact (h S s t).1.1 j n e b y
  · rw [relation_at d m]
    exact (h S s t).1.2 b m
  exact (residual d ((mem_boxAt d).mp b).1 k r j Z S).mpr ((h S s t).2 j n e b y)

theorem measured (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (s : S ⊆ u.toFinset) (t : S.card ≤ k) (p : tests u k r Z) :
    score (answer k Z) u (bits S) = bit S := by
  rw [answer,constantAt_score,sumOf_score (by simp)]
  exact sound d v s t ((tests_iff d).mp p S s t)

end
end Erdos1189.Indicator
