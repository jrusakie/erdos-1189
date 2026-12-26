import Erdos1189.EarlyRecipe
/-! Multiplicative decoding, in any order even when the lifts do not commute. -/
namespace Erdos1189.Spectral
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Fibre Erdos1189.Grid
open scoped Classical
variable {K Z : Type} [Field K] {L k m j n s i r d p h : ℕ} {u : List ℕ}
    {U : Finset ℕ} {b c : Index} {ξ : K} {y z : ℕ → ℤ} {E : Index → Index → Prop}

variable {D : Finset (Direction E)} {w : Direction E → ℕ} {f : Choice}

theorem read_digit (a : U.card = k) (p : 0 < L) (η : IsPrimitiveRoot ξ L)
    (r : equalWeight L U E) (q : Placement L k U) (l : h ∈ U) (t : j ∈ U)
    (v : realizes U L h j d D w) (g : d ∣ L) (n : ℕ) :
    reading U D w (code E ξ q) = (ξ^(L/d))^n ↔ n + q.val.2 h ≡ q.val.2 j [MOD d] := by
  have z := η.ne_zero p.ne'
  have e : L/d ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd p g) (Nat.pos_of_dvd_of_pos g p))
  rw [extracted a p η r q l t v,eq_comm,eq_div_iff (pow_ne_zero _ (pow_ne_zero _ z)),
    ←pow_add,←pow_mul,←pow_mul]
  rw [←Nat.ModEq.mul_left_cancel_iff' e,Nat.div_mul_cancel g]
  exact ⟨power_same p η,same_power η⟩

variable {V : Type} [AddCommGroup V] [Module K V]
  {M : Direction E → V → V} {ρ : Direction E → K} {l : V →ₗ[K] K}

def signed_map (K : Type) [Field K] [Module K V] (U : Mask) (M : Direction E → V → V)
    (t : Direction E) (x : V) := clean U t (1 : K) • M t x

def combine (K : Type) [Field K] [Module K V] (U : Mask) (M : Direction E → V → V)
    (w : Direction E → ℕ) : List (Direction E) → V → V
  | [] => id
  | t::s => (signed_map K U M t)^[w t] ∘ combine K U M w s

theorem iterates (U : Mask) (z : ∀ t x, l (M t x) = ρ t * l x) (t : Direction E)
    (n : ℕ) (x : V) :
    l ((signed_map K U M t)^[n] x) = (clean U t (ρ t))^n * l x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',signed_map,map_smul,z,ih,smul_eq_mul,pow_succ]
    unfold clean
    ring

theorem combined (U : Mask) (z : ∀ t x, l (M t x) = ρ t * l x)
    (w : Direction E → ℕ) {s : List (Direction E)} (d : s.Nodup) (x : V) :
    l (combine K U M w s x) = reading U s.toFinset w ρ * l x := by
  induction s with
  | nil => simp [combine,reading]
  | cons t s ih =>
    obtain ⟨v,g⟩ := List.nodup_cons.mp d
    rw [combine,Function.comp_apply,iterates U z,ih g,List.toFinset_cons]
    rw [reading,reading,prod_insert (by simpa using v),mul_assoc]

end
end Erdos1189.Spectral
