import Erdos1189.OrbitRatios
import Erdos1189.Sun
namespace Erdos1189.Barrier
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K R : Type} [Field K] [Field R] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {P : Collection}

/-! Deleting the largest member of the divisor example. -/

def deficit (p : ℕ) := (sunSet p).erase (2^(p-1)*p)
def label (p : ℕ) (j : ZMod (p-1)) := 2^j.val * p

theorem proper_subset (q : p.Prime) : deficit p ⊂ sunSet p :=
  erase_ssubset ((mem_sunSet q).mpr ⟨dvd_refl _,
    q.one_lt.trans_le (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))⟩)

theorem low_label (q : p.Prime) (a : 1 ≤ n) (b : n ≤ p-1) : 2^n ∈ deficit p := by
  have g : 2^n ∣ (2:ℕ)^(p-1) := Nat.pow_dvd_pow _ b
  have h : 2^(p-1) < 2^(p-1)*p := lt_mul_of_one_lt_right (pow_pos (by decide) _) q.one_lt
  exact mem_erase.mpr ⟨((Nat.le_of_dvd (by positivity) g).trans_lt h).ne,
    (mem_sunSet q).mpr ⟨dvd_mul_of_dvd_left g _,Nat.one_lt_pow (by omega) (by decide)⟩⟩

theorem high_label (q : p.Prime) [NeZero (p-1)] (j : ZMod (p-1)) :
    label p j ∈ deficit p := by
  have y := j.val_lt
  have f : 2^j.val < (2:ℕ)^(p-1) := pow_lt_pow_right₀ (by decide) y
  exact mem_erase.mpr ⟨(Nat.mul_lt_mul_of_pos_right f q.pos).ne,
    (mem_sunSet q).mpr ⟨mul_dvd_mul (Nat.pow_dvd_pow _ y.le) (dvd_refl _),
    q.one_lt.trans_le (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))⟩⟩

theorem injective (q : p.Prime) [NeZero (p-1)] : Function.Injective (label p) :=
  fun _ _ f => ZMod.val_injective _ ((Nat.pow_right_injective (by decide : 1 < 2))
    (Nat.eq_of_mul_eq_mul_right q.pos f))

theorem coprime (q : p.Prime) (h : 3 ≤ p) (n : ℕ) : ¬ p ∣ 2^n :=
  fun e => (not_le.mpr h) (Nat.le_of_dvd (by decide : 0 < 2) (q.dvd_of_dvd_pow e))

theorem full_period (q : p.Prime) (h : 3 ≤ p) :
    period (deficit p) = 2^(p-1)*p := by
  have : NeZero (p-1) := ⟨by omega⟩
  apply Nat.dvd_antisymm
  · exact lcm_dvd fun _ m => ((mem_sunSet q).mp ((proper_subset q).1 m)).1
  have d : p ∈ deficit p := by simpa [label] using high_label q 0
  exact (q.coprime_iff_not_dvd.mpr (coprime q h _)).symm.mul_dvd_of_dvd_of_dvd
    (divides_period (low_label q (by omega) le_rfl)) (divides_period d)

theorem slope [Fact p.Prime] [NeZero (p-1)] (h : 3 ≤ p) (j : ZMod (p-1)) :
    ((period (deficit p) / label p j : ℕ) : ZMod p) = dyadic p (-j) := by
  have q : p.Prime := Fact.out
  have e : j.val < p-1 := j.val_lt
  have b : period (deficit p) = 2^(p-1-j.val) * label p j := by
    rw [full_period q h,label,←mul_assoc,←pow_add,Nat.sub_add_cancel e.le]
  have r : ((p-1-j.val : ℕ) : ZMod (p-1)) = -j := by
    rw [Nat.cast_sub e.le,ZMod.natCast_zmod_val,ZMod.natCast_self,zero_sub]
  rw [b,Nat.mul_div_cancel _ (by unfold label; positivity),Nat.cast_pow,Nat.cast_ofNat,
    ← reduce h, r]

end
end Erdos1189.Barrier
