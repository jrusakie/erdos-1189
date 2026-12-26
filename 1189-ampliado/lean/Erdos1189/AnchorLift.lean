import Erdos1189.PrimeDirections
/-! Full prime ranks separate any two words modulo a common translation. -/
namespace Erdos1189.Spectral
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Fibre Erdos1189.Grid
open scoped Classical
variable {K Z : Type} [Field K] {L k m j n s i r d p h : ℕ} {u : List ℕ}
    {U : Finset ℕ} {b c : Index} {ξ : K} {y z : ℕ → ℤ} {E : Index → Index → Prop}

def weighted (L : ℕ) (z : ℕ → ℤ) := fun i => (↑(L/i : ℕ) : ℤ) * z i

def equalWeight (L : ℕ) (U : Mask) (E : Index → Index → Prop) :=
  ∀ b c, E b c → b.support ⊆ U ∧ c.support ⊆ U ∧ load L b ≡ load L c [MOD L]

theorem dot_shift (s : b.support ⊆ U) (t : ℤ) :
    dot U b (weighted L (fun i => z i - t)) =
      dot U b (weighted L z) - (load L b : ℤ) * t := by
  rw [load,Finsupp.sum_of_support_subset b s _ (by simp)]
  simp only [dot,weighted,Nat.cast_sum,Nat.cast_mul,sum_mul,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem recenter (f : equalWeight L U E) (w : blind U E L (weighted L z)) (t : ℤ) :
    blind U E L (weighted L (fun i => z i - t)) := by
  intro b c m
  obtain ⟨s,v,e⟩ := f b c m
  have y := Int.natCast_modEq_iff.mpr e.symm
  rw [dot_shift s,dot_shift v,sub_sub_sub_comm,←sub_mul]
  exact dvd_sub (w b c m) (dvd_mul_of_dvd_left y.dvd _)

theorem slice_power (v : ∀ i ∈ U, i ∣ L)
    (f : equalWeight L U E) (w : blind U E L (weighted L z))
    (q : p.Prime) (e : h ∈ U) (g : full U E p h) (t : p^n ∣ L) :
    ∀ i ∈ U, (↑(p^n : ℕ) : ℤ) ∣ weighted L (fun j => z j - z h) i := by
  apply lift_test g q.pos e
  · simp [weighted]
  · intro j a l
    have r := (q.coprime_iff_not_dvd.mpr l).pow_left n
    have y : p^n ∣ L/j := r.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' (v j a)]; exact t)
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr y) _
  exact fun b c m => (Int.natCast_dvd_natCast.mpr t).trans (recenter f w (z h) b c m)

theorem strip (l : 0 < L) (q : p.Prime) (u : i ∣ L) (t : p^n ∣ i) {a : ℤ}
    (j : (↑(p^L.factorization p : ℕ) : ℤ) ∣ (↑(L/i : ℕ) : ℤ)*a) :
    (↑(p^n : ℕ) : ℤ) ∣ a := by
  let Q := p^L.factorization p
  let R := L / Q
  have y : (i : ℤ) ∣ (R : ℤ)*a := by
    apply Int.dvd_of_mul_dvd_mul_left (show (Q : ℤ) ≠ 0 from by
      have := q.pos; unfold Q; positivity)
    have g : (Q : ℤ)*R = L := by exact_mod_cast Nat.mul_div_cancel' (Nat.ordProj_dvd L p)
    have b : (i : ℤ)*↑(L/i : ℕ) = L := by exact_mod_cast Nat.mul_div_cancel' u
    rw [←mul_assoc,g,←b,mul_assoc,mul_comm (Q:ℤ)]
    exact mul_dvd_mul_left _ j
  have x : (p^n).Coprime R := (Nat.coprime_ordCompl q l.ne').pow_left n
  exact x.isCoprime.dvd_of_dvd_mul_left ((Int.natCast_dvd_natCast.mpr t).trans y)

theorem relative (l : 0 < L) (v : ∀ i ∈ U, i ∣ L)
    (f : equalWeight L U E) (w : blind U E L (weighted L z)) (a : detects U L E)
    (u : i ∈ U) (t : j ∈ U) (x : d ∣ i) (y : d ∣ j) :
    (d : ℤ) ∣ z i - z j := by
  have s (p n : ℕ) (q : p.Prime) (b : p^n ∣ d) :
      (↑(p^n : ℕ) : ℤ) ∣ z i - z j := by
    by_cases g : n = 0
    · simp [g]
    have r : p ∣ L := (dvd_pow_self p g).trans ((b.trans x).trans (v i u))
    obtain ⟨h,e,_,k⟩ := a p q r
    have d := slice_power v f w q e k (Nat.ordProj_dvd L p)
    have l₁ := strip l q (v _ u) (b.trans x) (d _ u)
    have l₂ := strip l q (v _ t) (b.trans y) (d _ t)
    simpa only [sub_sub_sub_cancel_right] using dvd_sub l₁ l₂
  rw [←Int.dvd_natAbs,Int.natCast_dvd_natCast]
  exact (Nat.dvd_iff_prime_pow_dvd_dvd _ d).mpr (fun p n q t => Int.natCast_dvd_natCast.mp <| Int.dvd_natAbs.mpr (s p n q t))

end
end Erdos1189.Spectral
