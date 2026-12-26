import Erdos1189.RelativePitch
/-! Full direction ranks at the guaranteed degree. -/
namespace Erdos1189.Spectral
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Fibre Erdos1189.Grid
open scoped Classical
variable {K Z : Type} [Field K] {L k m j n s i r d p h : ℕ} {u : List ℕ}
    {U : Finset ℕ} {b c : Index} {ξ : K} {y z : ℕ → ℤ} {E : Index → Index → Prop}

theorem span_steps (a : blind U (Link L U) p y) (t : i ∈ U)
    {P : ℕ → Index} (h : Ladder L U i P) (n : ℕ) :
    (p : ℤ) ∣ dot U (P n) y - dot U (P 0) y - (n : ℤ)*y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have w := a _ _ (h.adjacent t n)
    rw [dot_add,dot_unit t] at w
    convert dvd_add w ih using 1
    push_cast
    ring

theorem span_bridge (a : blind U (Link L U) p y) (t : i ∈ U) (l : j ∈ U)
    {P Q : ℕ → Index} (b : Ladder L U i P) (c : Ladder L U j Q)
    (s : m * (L/i) = n * (L/j)) : (p : ℤ) ∣ (m : ℤ) * y i - (n : ℤ) * y j := by
  have t₁ := span_steps a t b m
  have t₂ := span_steps a l c n
  have v := a _ _ (meet b c s)
  rw [dot_add,dot_add] at v
  convert dvd_sub v (dvd_sub t₁ t₂) using 1
  ring

theorem link_test (w : ∀ i ∈ U, i ∣ L) (v : 0 < L)
    (g : ∀ i ∈ U, ∃ P, Ladder L U i P) (q : p.Prime) (u : h ∈ U)
    (e : p^L.factorization p ∣ h) : full U (Link L U) p h := by
  intro y j _ a i l
  let d := p^i.factorization p
  have t : d ∣ i := Nat.ordProj_dvd i p
  have x : d ∣ h :=
    ((q.pow_dvd_iff_le_factorization v.ne').mp (t.trans (w _ l)) |>
      pow_dvd_pow p).trans e
  obtain ⟨P,b⟩ := g _ l
  obtain ⟨Q,c⟩ := g _ u
  have z := span_bridge a l u b c ((meet_divisor (w _ l) t).trans
    (meet_divisor (w _ u) x).symm)
  have f : (p : ℤ) ∣ (↑(i/d : ℕ) : ℤ)*y i :=
    (dvd_sub_left (dvd_mul_of_dvd_right j (↑(h/d : ℕ) : ℤ))).mp z
  exact (Nat.coprime_ordCompl q (ne_zero_of_dvd_ne_zero v.ne' (w _ l))).isCoprime.dvd_of_dvd_mul_left f

theorem enough_links (w : ∀ i ∈ U, 1 < i) (g : ∀ i ∈ U, ∃ P, Ladder (period U) U i P) :
    detects U (period U) (Link (period U) U) := by
  intro p q d
  obtain ⟨h,u,_,t⟩ := Grid.power_witness w (Nat.mem_primeFactors.mpr ⟨q,d,period_ne w⟩)
  have e : p^(period U).factorization p ∣ h := by rw [t]; exact Nat.ordProj_dvd _ _
  exact ⟨h,u,e,link_test (fun _ m => divides_period m)
    (Nat.pos_of_ne_zero (period_ne w)) g q u e⟩

end
end Erdos1189.Spectral
