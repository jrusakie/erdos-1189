import Erdos1189.PackedRead
namespace Erdos1189.Packed
open Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}
variable {F : Device → Device} {P : Readout → Readout} {M N : Readout}

/-! Equality of all weighted contractions through degree k implies
equality of the optimizing support, with the original tie rule. -/

theorem distribution (d : u.Nodup) (v : legal u) (f : sound u k x F)
    (g : short u k P) (t : j ≤ k) (p : ℕ → ℕ → ℚ) :
    sumAt u j (run F P u) p = sumAt u j (program u) p := by
  rw [at_degree d,at_degree d]
  apply sum_congr rfl
  intro S s
  obtain ⟨q,h⟩ := mem_powersetCard.mp s
  rw [agrees d v f g q (h.le.trans t)]

theorem same_pick (d : u.Nodup) (v : legal u) (f : sound u k x F)
    (g : short u k P) (t : j ≤ k) :
    Indicator.pick u j (run F P u) = Indicator.pick u j (program u) := by
  have y : Indicator.subtotal u (run F P u) j = Indicator.subtotal u (program u) j := by
    funext D
    exact distribution d v f g t _
  exact congrArg (fun w : Mask → ℚ =>
    Scalar.trim (fun D => 0 < w D) (u.toFinset.sort (· ≥ ·)) u.toFinset) y

structure Passes where
  digits : ℕ → ℕ → Device → Device
  bits : ℕ → ℕ → Readout → Readout

def certified (A : Passes) :=
  ∀ k x, sound (sites k x) k (x+1) (A.digits k x) ∧ short (sites k x) k (A.bits k x)

theorem available : ∃ A, certified A := by
  have h (k x : ℕ) := by
    obtain ⟨d,v,_⟩ := site_ok k x
    have b : ∀ i ∈ sites k x, i ≤ x+1 := by
      intro i m
      have g : i ∈ Profile.core k x := (mem_sort _).mp m
      exact Nat.le_succ_of_le (mem_Icc.mp (mem_filter.mp (Profile.contained _ _ g)).1).2
    exact compressors d v b (Nat.succ_pos _) k
  choose D f using fun (k x : ℕ) => (h k x).1
  choose B g using fun (k x : ℕ) => (h k x).2
  exact ⟨⟨D,B⟩,fun k x => ⟨f k x,g k x⟩⟩

def tableAt (A : Passes) (k x : ℕ) :=
  run (A.digits k x) (A.bits k x) (sites k x)

def amount (A : Passes) (k x : ℕ) :=
  subtotal (sites k x) (tableAt A k x) k (Profile.core k x)

variable {C : Passes}

theorem exact_at (h : certified C) (k x : ℕ) : amount C k x = Orbit.box k x := by
  obtain ⟨d,v,_⟩ := site_ok k x
  obtain ⟨f,g⟩ := h k x
  exact distribution d v f g le_rfl _

theorem threshold (h : certified C) (k x : ℕ) :
    IsLeast (largestModulus k) x ↔ 0 < amount C k x ∧ amount C k (x-1) = 0 := by
  rw [exact_at h,exact_at h,Orbit.threshold]

theorem population (h : certified C) (k : ℕ) :
    amount C k (3 * 2^(k-3)) = irreducibleCount k :=
  (exact_at h _ _).trans (Orbit.all k)

end
end Erdos1189.Packed
