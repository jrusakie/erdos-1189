import Erdos1189.PeriodicPrice
namespace Erdos1189.Compression
open Erdos1189.Phase Finset Matrix Erdos1189.Register Erdos1189.Span Erdos1189.Tape Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {α β γ : Type} {S₀ : Type} [Fintype S₀]
variable {e c b z : Index} {P : Collection} {w : Quote k} {A S T C : Mask}

/-! With one decoration fixed, the whole inverse hit-count has a
program of width L. The independent verifier will not form it. -/

variable [NeZero (period u.toFinset)]

def invertHits (k : ℕ) (u : List ℕ) [NeZero (period u.toFinset)] (c : Index) : Decorated k :=
  remainder (period u.toFinset)
    (fun j (a : Letter) => ((a.2.2 * unitAt u j : ℕ) : ZMod (period u.toFinset)))
    (fun t => ((c.support.filter (fun i => t.val ≡ c i - 1 [MOD i])).card : FieldAt k)⁻¹)

theorem inv_size (k : ℕ) (c : Index) : width (invertHits k u c) = period u.toFinset :=
  remainder_width _ _ _

theorem inv_score (k : ℕ) (d : u.Nodup) (s : c ∈ opts token u) (e b z : Index) :
    score (invertHits k u c) u (Tape.letters e b z) = (hits k u c z)⁻¹ := by
  have t := ((tokens d).mp s).1
  rw [invertHits,remainder_score _ _ _ _ d]
  simp only [Tape.letters,←Nat.cast_sum,ZMod.val_natCast,hits,struck]
  congr 3
  apply filter_congr
  intro i m
  unfold Nat.ModEq
  rw [Nat.mod_mod_of_dvd _ (divides_period (t m))]
  rfl

def sheet (M : Plain k) (c : Index) (u : List ℕ) [NeZero (period u.toFinset)] : Decorated k :=
  times (reletter M (fun _ (a : Letter) => a.1))
    (times (allOf _ (fun j (a : Letter) => a.2.1 = c j)) (invertHits k u c))

theorem sheet_size (M : Plain k) (c : Index) :
    width (sheet M c u) = width M * (2 * period u.toFinset) := by
  rw [sheet,(widths _ _).2,(widths _ _).2,inv_size]
  rfl

theorem sheet_score (d : u.Nodup) (M : Plain k) (s : c ∈ opts token u)
    (m : b ∈ opts token u) (e z : Index) :
    score (sheet M c u) u (Tape.letters e b z) =
      if b = c then score M u e / hits k u c z else 0 := by
  have y : (∀ i ∈ u, b i = c i) ↔ b = c :=
    ⟨ext_index ((tokens d).mp m).1 ((tokens d).mp s).1,fun j _ _ => by rw [j]⟩
  rw [sheet,times_score,reletter_score,times_score,all_score,inv_score _ d s]
  simp [Tape.letters,y,div_eq_mul_inv]

end
end Erdos1189.Compression
