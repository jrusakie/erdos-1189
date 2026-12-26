import Erdos1189.TapeCircuits
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}
open Erdos1189.Register

/-! Universal local check. The only concrete word needed is the
one which supplies a nonzero value. -/

variable (u : List ℕ) (r x : ℕ) (A : Mask) (W Q : Plain k) (R : Decorated k)

def reveals (e : Index) :=
  e.support ⊆ A ∧ (∀ i ∈ u, e i ≤ r+1) ∧ score (cost u x A R) u e ≠ 0

def success (M : Machine (FieldAt k) ℕ) (u : List ℕ) (r : ℕ) :=
  ∃ J, checks M (power r) J u

def inspect :=
  A ⊆ u.toFinset ∧ A.card = k ∧ x ∈ u ∧
  (∃ J, checks (firstTest u x A R) (alphabet r) J u) ∧
  success (secondTest u r x A W Q R) u r ∧ ∃ e, reveals u r x A R e

theorem reveal_iff (d : u.Nodup) (v : ∀ i ∈ u, 1 < i) (m : x ∈ u)
    (t : A ⊆ u.toFinset) :
    (∃ e, reveals u r x A R e) ↔ visible u r (rule k x A) (quotient u R) A := by
  constructor
  · rintro ⟨e,s,p,a⟩
    rw [cost_score u x A R d v m] at a
    exact ⟨e,(power_iff d).mpr ⟨s.trans t,p⟩,s,a⟩
  rintro ⟨e,h,s,l⟩
  rw [←cost_score u x A R d v m] at l
  exact ⟨e,s,((power_iff d).mp h).2,l⟩

theorem inspect_iff (d : u.Nodup) (l : u.toFinset = stock k x) :
    inspect u r x A W Q R ↔
      A ⊆ u.toFinset ∧ A.card = k ∧ x ∈ u ∧
      equations u r (rule k x A) (quotation u W) (quotation u Q) (quotient u R) ∧
      visible u r (rule k x A) (quotient u R) A := by
  have v : ∀ i ∈ u, 1 < i := fun i z => proper k x i (l ▸ List.mem_toFinset.mpr z)
  rw [inspect,success,Register.test_iff _ _ d,Register.test_iff _ _ d]
  apply and_congr_right
  intro t
  apply and_congr_right
  intro _
  apply and_congr_right
  intro m
  rw [first_iff u r x A R d v m,second_iff u r x A W Q R d l m,
    reveal_iff u r x A R d v m t,equations,and_assoc]

theorem accept (h : 1 ≤ k) (d : u.Nodup) (l : u.toFinset = stock k x)
    (s : inspect u r x A W Q R) : result k x A := by
  obtain ⟨t,f,_,a,n⟩ := (inspect_iff u r x A W Q R d l).mp s
  exact sufficient h l d t f a n

end
end Erdos1189.Tape
