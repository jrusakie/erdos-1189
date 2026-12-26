import Erdos1189.TapeHits
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}

/-! Each modulus in the fault counter is at most the height.
There are fewer than characteristic k faults, so zero is exact. -/

def component (L p : ℕ) := p^L.factorization p
def wrong (U : Mask) (e : Index) :=
  (period U).primeFactors.filter (fun p => ¬component (period U) p ∣ load (period U) e)
def fault (k : ℕ) (U : Mask) (e : Index) : FieldAt k :=
  (((wrong U e).card + if k < e.support.card then 1 else 0 : ℕ) : FieldAt k)

theorem small_components (l : U = stock k x) (t : p ∈ (period U).primeFactors) :
    p ∈ Icc 2 k ∧ 0 < component (period U) p ∧ component (period U) p ≤ x := by
  subst U
  obtain ⟨i,m,e,h⟩ := power_witness (proper k x) t
  have b := (Nat.mem_primeFactors.mp e).1
  refine ⟨mem_Icc.mpr ⟨b.two_le,((mem_filter.mp m).2 _ e).1⟩,pow_pos b.pos _,?_⟩
  rw [component,h]
  exact (Nat.le_of_dvd (Nat.zero_lt_of_lt (proper k x _ m)) (Nat.ordProj_dvd i p)).trans
    (mem_Icc.mp (mem_filter.mp m).1).2

theorem wrong_empty (v : ∀ i ∈ U, 1 < i) :
    wrong U e = ∅ ↔ period U ∣ load (period U) e := by
  constructor
  · intro j
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p n q t
    rcases Nat.eq_zero_or_pos n with rfl|b
    · simp
    have d : p ∈ (period U).primeFactors := Nat.mem_primeFactors.mpr
      ⟨q,(dvd_pow_self _ b.ne').trans t,period_ne v⟩
    have h : component (period U) p ∣ load (period U) e := by
      by_contra f
      have m : p ∈ wrong U e := mem_filter.mpr ⟨d,f⟩
      simp [j] at m
    exact (Nat.pow_dvd_pow p ((q.pow_dvd_iff_le_factorization (period_ne v)).mp t)).trans h
  intro t
  apply eq_empty_of_forall_notMem
  intro p m
  exact (mem_filter.mp m).2 ((Nat.ordProj_dvd _ _).trans t)

theorem fault_zero (y : 1 ≤ k) (v : U = stock k x) :
    fault k U e = 0 ↔ e.support.card ≤ k ∧ period U ∣ load (period U) e := by
  have g : wrong U e ⊆ Icc 2 k := fun _ m => (small_components v (mem_filter.mp m).1).1
  have a := card_le_card g
  rw [Nat.card_Icc] at a
  let l := if k < e.support.card then 1 else (0 : ℕ)
  have f : (wrong U e).card + l < characteristic k := by
    have := (sizes k).2.1
    unfold l
    split <;> omega
  rw [fault,ZMod.natCast_eq_zero_iff,←wrong_empty (by rw [v]; exact proper k x)]
  change characteristic k ∣ (wrong U e).card + l ↔ _
  rw [←card_eq_zero]
  have z : characteristic k ∣ (wrong U e).card + l ↔ (wrong U e).card + l = 0 :=
    ⟨fun h => Nat.eq_zero_of_dvd_of_lt h f,fun t => by rw [t]; exact dvd_zero _⟩
  rw [z]
  unfold l
  split <;> omega

theorem ledger_iff (y : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup) :
    e ∈ ledger u.toFinset k r ↔ e ∈ opts (power r) u ∧ fault k u.toFinset e = 0 := by
  simp only [entry_iff,Row.On,Valid,power_iff d,fault_zero y v,List.mem_toFinset]
  tauto

end
end Erdos1189.Tape
