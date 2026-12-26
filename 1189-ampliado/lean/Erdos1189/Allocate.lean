import Erdos1189.PeriodicHit
namespace Erdos1189.Compression
open Erdos1189.Phase Finset Matrix Erdos1189.Register Erdos1189.Span Erdos1189.Tape Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {α β γ : Type} {S₀ : Type} [Fintype S₀]
variable {e c b z : Index} {P : Collection} {w : Quote k} {A S T C : Mask}

/-! Each fixed support needs just one marked positive, independent of
the entries on that support which have nonzero discrepancies. -/

variable {B : Mask → Prop}

def net (k r : ℕ) (u : List ℕ) (w : Quote k) (e : Index) :=
  if e ∈ ledger u.toFinset k r then gap r w e else 0

def serves (k r : ℕ) (u : List ℕ) (B : Mask → Prop) (w : Quote k)
    (S : Mask) (M : Decorated k) :=
  constantAlong u r B (quotient u M) ∧
  ∀ e ∈ opts (power r) u, Tape.response u B (quotient u M) e =
    if e.support = S then net k r u w e else 0

theorem done (k r : ℕ) (u : List ℕ) (B : Mask → Prop) (w : Quote k)
    (S : Mask) (h : ∀ e, e.support = S → net k r u w e = 0) :
    serves k r u B w S (Register.zero _ _) := by
  constructor
  · intro e _ c _ z _
    simp [Tape.contribution,quotient,score_zero]
  intro e _
  have y : (if e.support = S then net k r u w e else 0) = 0 := by
    split
    · exact h _ ‹_›
    rfl
  simp [y,Tape.response,Tape.contribution,quotient,score_zero]

theorem account (v : u.toFinset = stock k x) (d : u.Nodup) (l : u ≠ [])
    (p : policy u.toFinset k B) (g : record k x r P w) (S : Mask) :
    ∃ M : Decorated k, width M ≤ layerSize k r * (2 * period u.toFinset) ∧
      serves k r u B w S M := by
  by_cases a : ∀ e, e.support = S → net k r u w e = 0
  · exact ⟨_,(empty_width _ _).le.trans (Nat.zero_le _),done k r u B w S a⟩
  push Not at a
  obtain ⟨t,h,y⟩ := a
  subst S
  have t₀ : t ∈ ledger u.toFinset k r := Classical.byContradiction
    fun b => y (ite_eq_right b)
  rw [net,ite_eq_left t₀] at y
  obtain ⟨c,m,h,q⟩ := certificate_needed v d p g t₀ y
  have s := (entry_iff.mp t₀).1
  obtain ⟨M,i,o⟩ := single d l s.1 s.2 r (net k r u w)
  let _ : NeZero (period u.toFinset) := ⟨period_ne (v ▸ proper k x)⟩
  have c₀ : ∀ e ∈ opts (power r) u, ∀ b ∈ opts token u, ∀ z,
      Tape.contribution u B (quotient u (sheet M c u)) e b z =
        if b = c then (if e.support = t.support then net k r u w e else 0) else 0 := by
    intro e j b a z
    unfold Tape.contribution quotient
    rw [sheet_score d M m a,o e j]
    by_cases f : b = c
    · subst b
      by_cases n : e.support = t.support
      · have b : c.support ⊆ e.support ∧ B c.support := by rw [n]; exact h
        rw [ite_eq_left b,ite_eq_left rfl,ite_eq_left n,mul_div_cancel₀ _ (q z),ite_eq_left rfl]
      simp [n]
    simp [f]
  refine ⟨sheet M c u,by rw [sheet_size]; exact Nat.mul_le_mul_right _ i,?_,?_⟩
  · exact fun e j b a z _ => (c₀ _ j _ a z).trans (c₀ _ j _ a 0).symm
  intro e j
  rw [Tape.response,sum_eq_single_of_mem _ m,c₀ _ j _ m 0,ite_eq_left rfl]
  intro b a f
  rw [c₀ _ j _ a 0,ite_eq_right f]

end
end Erdos1189.Compression
