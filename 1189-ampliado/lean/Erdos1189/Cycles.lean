import Erdos1189.Retain
import Erdos1189.Optimal

/-! Sieve by period, then use the first-gap rule within each period.
The chosen implementations need no supplied list of supports or residues. -/
namespace Erdos1189.Grid
open Finset

def candidates (x N : ℕ) := (pool x).filter (· ∣ N)

def cycles (k x : ℕ) := (Icc 1 (2^(k-1))).filter fun N =>
  cost N < k ∧ k ≤ (candidates x N).card ∧
  ∀ p ∈ N.primeFactors, p^(N.factorization p + 1) ≤ x

def onCycle (k x N : ℕ) : Collection :=
  let U := candidates x N
  (minimal (pivots (range (period U)) U k (threshold k) (cuts (width k)))).filter
    fun S => S.card = k ∧ period S = N

def fastLayer (k x : ℕ) := (cycles k x).biUnion (onCycle k x)

theorem cycle_valid {x N : ℕ} (d : ℕ) (h : d ∈ candidates x N) : 1 < d :=
  (mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1).1

theorem onCycle_iff {k x N : ℕ} {S : Mask} :
    S ∈ onCycle k x N ↔ S ⊆ candidates x N ∧ IsIrreducibleCoveringSet S ∧
      S.card = k ∧ period S = N := by
  let U := candidates x N
  have pos : ∀ d ∈ U, 0 < d := fun d h => Nat.zero_lt_one.trans (cycle_valid d h)
  unfold onCycle
  dsimp only
  rw [mem_filter,pivot_minimal pos]
  change S ∈ spectrum U k _ _ ∧ _ ↔ _
  rw [spectrum_iff cycle_valid]
  exact ⟨fun ⟨⟨sub,_,hi⟩,s,e⟩ => ⟨sub,hi,s,e⟩,
    fun ⟨sub,hi,s,e⟩ => ⟨⟨sub,s.le,hi⟩,s,e⟩⟩

theorem eligible {S : Mask} {k x : ℕ} (h : IsIrreducibleCoveringSet S)
    (c : S.card = k) (b : ∀ d ∈ S, d ≤ x) :
    period S ∈ cycles k x ∧ S ⊆ candidates x (period S) := by
  have sb : S ⊆ candidates x (period S) := fun _ hd =>
    mem_filter.mpr ⟨pool_mem h b hd,divides_period hd⟩
  have pc := cutoff h
  have co := simpson h
  rw [c] at pc co
  have pd := Nat.pos_of_ne_zero (period_ne h.1.1)
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pd,pc⟩,co,c ▸ card_le_card sb,?_⟩,sb⟩
  intro p hp
  obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp hp
  exact power_bound h pr (pr.factorization_pos_of_dvd ne dv)
    (Nat.ordProj_dvd _ _) b

theorem fastLayer_eq (k x : ℕ) : fastLayer k x = layer k x := by
  ext S
  simp only [fastLayer,mem_biUnion,layer_iff,onCycle_iff]
  constructor
  · rintro ⟨N,_,sub,hi,e,_⟩
    exact ⟨hi,e,fun d hd => (mem_Icc.mp (mem_filter.mp (mem_filter.mp (sub hd)).1).1).2⟩
  · rintro ⟨h,c,b⟩
    obtain ⟨hp,sub⟩ := eligible h c b
    exact ⟨period S,hp,sub,h,c,rfl⟩

def exactValue (k : ℕ) : Option ℕ :=
  pick (fun x => (fastLayer k x).image (fun S => S.sup id)) k (k+1)

theorem exactValue_eq (k : ℕ) : exactValue k = minimum k := by
  unfold exactValue minimum heights
  simp only [fastLayer_eq]

end Erdos1189.Grid
