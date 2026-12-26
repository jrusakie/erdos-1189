import Erdos1189.OrbitAdd
namespace Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}

/-! Characters are a proof tool only. The algorithm itself is
rational and uses no roots of unity or splitting field. -/

def base (U : Mask) (ξ : ℂ) (i : ℕ) := ξ ^ (period U / i)

def amp (U : Mask) (ξ : ℂ) (a : ℕ → ℕ) (e : Index) :=
  ∏ i ∈ U, (base U ξ i ^ a i) ^ e i

def view (u : List ℕ) (ξ : ℂ) (X : Device) (S : Mask) (a : ℕ → ℕ) : ℂ :=
  ∑ e ∈ opts digit u, (value X u S e : ℂ) * amp u.toFinset ξ a e

variable (η : IsPrimitiveRoot ξ (period u.toFinset))

theorem law {i : ℕ} (p : 0 < L) (η : IsPrimitiveRoot ξ L) (h : i ∣ L) :
    IsPrimitiveRoot (ξ^(L/i)) i := by
  have t := Nat.pos_of_dvd_of_pos h p
  have w := Nat.div_pos (Nat.le_of_dvd p h) t
  have f : L/i ∣ L := ⟨i,(Nat.div_mul_cancel h).symm⟩
  have e := η.pow_of_dvd w.ne' f
  have z : L/(L/i) = i := by
    conv => lhs; lhs; rw [←Nat.div_mul_cancel h]
    exact Nat.mul_div_cancel_left _ w
  rw [z] at e
  exact e

include η

theorem primitive (v : legal u) (m : i ∈ u.toFinset) :
    IsPrimitiveRoot (base u.toFinset ξ i) i :=
  law (Nat.pos_of_ne_zero (period_ne v)) η (divides_period m)

omit η in
theorem periodic {t : ℂ} (e : t ^ i = 1) (m : ℕ) : t^(m%i) = t^m := by
  conv => rhs; rw [←Nat.mod_add_div m i,pow_add,pow_mul,e,one_pow,mul_one]

theorem amp_add (v : legal u) (a : ℕ → ℕ) (e b : Index) :
    amp u.toFinset ξ a (add u e b) = amp u.toFinset ξ a e * amp u.toFinset ξ a b := by
  rw [amp,amp,amp,←prod_mul_distrib]
  apply prod_congr rfl
  intro i m
  have p := primitive η v m
  rw [add_at (List.mem_toFinset.mp m),plusAt,←pow_add]
  apply periodic
  rw [←pow_mul,mul_comm,pow_mul,p.pow_eq_one,one_pow]

omit η in
theorem amp_zero (U : Mask) (ξ : ℂ) (a : ℕ → ℕ) : amp U ξ a 0 = 1 := by
  simp [amp]

omit η in
theorem load_amp (t : e.support ⊆ U) (ξ : ℂ) :
    amp U ξ (fun _ => 1) e = ξ ^ load (period U) e := by
  rw [amp,load,Finsupp.sum,←prod_pow_eq_pow_sum,prod_subset t]
  · exact prod_congr rfl fun i _ => by rw [pow_one,base,←pow_mul,mul_comm]
  intro i _ n
  simp [Finsupp.notMem_support_iff.mp n]

end
end Erdos1189.Orbit
