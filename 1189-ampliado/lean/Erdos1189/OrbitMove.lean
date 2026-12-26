import Erdos1189.OrbitProduct
namespace Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}

/-! Two averaging identities. One turns a divisibility test into a
simultaneous shift, the other forgets one component of an assignment. -/

def move (a : ℕ → ℕ) (n : ℕ) := fun i => a i + n
def vary (i : ℕ) (a : ℕ → ℕ) (n : ℕ) := fun j => a j + if j = i then n else 0

theorem amp_move (t : e.support ⊆ U) (ξ : ℂ) (a : ℕ → ℕ) (n : ℕ) :
    amp U ξ (move a n) e = amp U ξ a e * (ξ ^ load (period U) e) ^ n := by
  rw [←load_amp t,amp,amp,amp,←prod_pow,←prod_mul_distrib]
  exact prod_congr rfl fun i _ => by
    simp only [move,pow_add,mul_pow,pow_one,←pow_mul,Nat.mul_comm n]

theorem amp_site (m : i ∈ U) (ξ : ℂ) (a : ℕ → ℕ) (n : ℕ) (e : Index) :
    amp U ξ (vary i a n) e = amp U ξ a e * (base U ξ i ^ e i) ^ n := by
  let f (j : ℕ) := if j = i then (base U ξ i ^ e i)^n else 1
  have q : ∏ j ∈ U, f j = (base U ξ i ^ e i)^n := by
    rw [prod_eq_single_of_mem i m]
    · simp [f]
    exact fun j _ b => by simp [f,b]
  rw [←q,amp,amp,←prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases z : j = i
  · subst j
    simp only [vary,f,ite_true,pow_add,mul_pow,←pow_mul,Nat.mul_comm n]
  simp [vary,f,z]

theorem average_move (η : IsPrimitiveRoot ξ (period u.toFinset)) (v : legal u)
    (m : i ∈ u.toFinset) (s : e.support ⊆ u.toFinset) (a : ℕ → ℕ) :
    ∑ t ∈ range i, amp u.toFinset ξ (move a ((period u.toFinset/i)*t)) e =
    amp u.toFinset ξ a e * (if i ∣ load (period u.toFinset) e then (i : ℂ) else 0) := by
  rw [←character_sum (primitive η v m),mul_sum]
  apply sum_congr rfl
  intro t _
  rw [amp_move s,base,←pow_mul,←pow_mul,←pow_mul,Nat.mul_left_comm (load ..)]

theorem average_site (η : IsPrimitiveRoot ξ (period u.toFinset)) (v : legal u)
    (d : u.Nodup) (m : i ∈ u.toFinset) (h : e ∈ opts digit u) (a : ℕ → ℕ) :
    ∑ t ∈ range i, amp u.toFinset ξ (vary i a t) e =
    amp u.toFinset ξ a e * (if e i = 0 then (i : ℂ) else 0) := by
  have y : i ∣ e i ↔ e i = 0 :=
    ⟨fun z => Nat.eq_zero_of_dvd_of_lt z (site_lt d h (List.mem_toFinset.mp m)),
      fun z => by rw [z]; exact dvd_zero _⟩
  simp only [amp_site m,←mul_sum,character_sum (primitive η v m),y]

end
end Erdos1189.Orbit
