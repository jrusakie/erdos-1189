import Erdos1189.HullOne

namespace Erdos1189.Shell.Hull
open Finset Low
open scoped Classical
noncomputable section

variable {x d m i j y p q N : ℕ} {S : Finset ℕ}


theorem adjacent (hp : p.Prime) : p.Coprime (p+1) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have v : p ∣ 1 := by simpa using Nat.dvd_sub h (dvd_refl p)
  exact hp.one_lt.not_ge (Nat.le_of_dvd (by decide : 0 < 1) v)

theorem next_bound (hp : p.Prime) (hq : q.Prime) (t : q ∣ p+1) :
    q ≤ p ∨ (p = 2 ∧ q = 3) := by
  have l := Nat.le_of_dvd (Nat.succ_pos p) t
  have := hp.two_le
  have := hp.eq_two_or_odd
  have := hq.eq_two_or_odd
  omega

theorem extra_in (hp : p.Prime) (a : 0 < j) (c : p^j*(p+1) ≤ x)
    (w : 12 ≤ x) : p^j*(p+1) ∈ labels x := by
  have v := Nat.le_self_pow a.ne' p
  have b := hp.two_le
  have z := pow_pos hp.pos j
  refine mem_labels.mpr ⟨le_trans b (v.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos p))),
    c,w,fun q hq i u h => ?_⟩
  by_cases e : q = p
  · subst q
    have r := ((adjacent hp).pow_left i).dvd_of_dvd_mul_right h
    exact (Nat.mul_le_mul_right _ (Nat.le_of_dvd z r)).trans c
  have d := (((Nat.coprime_primes hq hp).mpr e).pow_left i).pow_right j
  have g := d.dvd_of_dvd_mul_left h
  have f := Nat.le_of_dvd (Nat.succ_pos p) g
  rcases next_bound hp hq ((dvd_pow_self _ u.ne').trans g) with l|⟨r,s⟩
  · by_cases eq : q+1 ≤ p
    · have r := Nat.mul_le_mul f (eq.trans v)
      rw [mul_comm (p+1)] at r
      exact r.trans c
    · omega
  · subst p
    subst q
    omega

theorem extra_out (hp : p.Prime) (a : 0 < j) (u : 2 < p^j) :
    p^j*(p+1) ∉ base x := by
  intro t
  obtain ⟨q,h⟩ := mem_base.mp t
  have y := largest h hp ((dvd_pow_self _ a.ne').trans (dvd_mul_right _ _))
  obtain ⟨hq,n,i,_,v,l,e⟩ := h
  by_cases r : q = p
  · subst q
    have d : p^(n+1) ∣ p^j*(p+1) := by rw [e]; exact dvd_mul_right _ _
    have f := Nat.le_of_dvd (pow_pos hp.pos j) (((adjacent hp).pow_left _).dvd_of_dvd_mul_right d)
    have h₁ := Nat.mul_le_mul_right i f
    have h₂ := Nat.mul_lt_mul_of_pos_left (show i < p+1 by omega) (pow_pos hp.pos j)
    exact e.symm.not_lt (h₁.trans_lt h₂)
  have f : q^(n+1) ∣ p^j*(p+1) := by rw [e]; exact dvd_mul_right _ _
  have g := ((Nat.coprime_primes hq hp).mpr r).pow_left (n+1) |>.pow_right j
  have s := g.dvd_of_dvd_mul_left f
  have d : p^j ∣ q^(n+1)*i := by rw [←e]; exact dvd_mul_right _ _
  have b := Nat.le_of_dvd v (g.symm.dvd_of_dvd_mul_left d)
  have z := next_bound hp hq ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans s)
  omega

end
end Erdos1189.Shell.Hull
