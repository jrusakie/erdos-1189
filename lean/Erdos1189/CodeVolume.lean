import Erdos1189.WCode

/-! A finite parameter selector independent of the prime number theorem.
Only the bills of the competing packets are needed, not their words. -/
namespace Erdos1189BBMST
open Finset
abbrev Plan := ℕ × ℕ
abbrev Packet := ℕ × (Unit → Finset (Finset ℕ))

def eligible (k : ℕ) (p : Plan) : Prop :=
  2 ≤ p.1 ∧ 1 ≤ p.2 ∧ k ≤ (p.1-1)^2 ∧ k ≤ p.2^2

instance eligibleDec (k : ℕ) (p : Plan) : Decidable (eligible k p) := by
  unfold eligible
  infer_instance

def menu (k : ℕ) := ((List.range (k+3)).product (List.range (k+2))).filter
  fun p => decide (eligible k p)

def plan (k : ℕ) (p : Plan) : Packet := packet k p.1 (Nat.sqrt k + 2) p.2

def choosePlan (k : ℕ) (cost : Plan → ℕ) : List Plan → Plan
  | [] => (k+2,k+1)
  | p :: ps =>
    let q := choosePlan k cost ps
    if cost p ≤ cost q then p else q

def chosen (k : ℕ) := choosePlan k (fun y => (plan k y).1) (menu k)
def volume (k : ℕ) := (plan k (chosen k)).1
def candidates (k : ℕ) := (plan k (chosen k)).2 ()

theorem chosen_ok (k : ℕ) : eligible k (chosen k) := by
  suffices ∀ L : List Plan, (∀ p ∈ L, eligible k p) → eligible k (choosePlan k (fun y => (plan k y).1) L) by
    exact this (menu k) fun p h => of_decide_eq_true (List.mem_filter.mp h).2
  intro L
  induction L with
  | nil =>
    simp only [choosePlan, eligible]
    have h : k ≤ (k+1)^2 := by nlinarith
    simpa using And.intro (by omega : 2 ≤ k+2) (And.intro (by omega : 1 ≤ k+1)
      (And.intro (by simpa using h : k ≤ (k+2-1)^2) h))
  | cons p ps ih =>
    intro h
    simp only [choosePlan]
    split
    · exact h _ List.mem_cons_self
    · exact ih fun r m => h r (List.mem_cons_of_mem _ m)

theorem price_le (k : ℕ) (cost : Plan → ℕ) :
    ∀ L : List Plan, ∀ p ∈ L, cost (choosePlan k cost L) ≤ cost p := by
  intro L
  induction L with
  | nil => simp
  | cons p ps ih =>
    intro q h
    simp only [choosePlan]
    split <;> rename_i z
    · rcases List.mem_cons.mp h with rfl | m
      · exact le_rfl
      · exact z.trans (ih _ m)
    · rcases List.mem_cons.mp h with rfl | m
      · exact le_of_not_ge z
      · exact ih _ m

theorem volume_le {k M K : ℕ} (em : M < k+3) (ek : K < k+2)
    (e : eligible k (M,K)) : volume k ≤ (packet k M (Nat.sqrt k+2) K).1 := by
  have m : (M,K) ∈ menu k := by simp [menu,em,ek,e]
  exact price_le k (fun p => (plan k p).1) (menu k) (M,K) m

theorem candidates_ok (k : ℕ) :
    {M : Finset ℕ | Erdos1189.IsIrreducibleCoveringSet M ∧ M.card = k} ⊆
        (candidates k : Set (Finset ℕ)) ∧
    Erdos1189.irreducibleCount k ≤ volume k ∧ (candidates k).card ≤ volume k := by
  have h := chosen_ok k
  exact packet_ok h.1 (by omega : 2 ≤ Nat.sqrt k + 2)
    (by simpa using Nat.lt_succ_sqrt' k) h.2.1

theorem schedule_bound {k M K : ℕ} (e : eligible k (M,K)) :
    (k/(M-1))^2 ≤ k ∧ (k/K)^2 ≤ k := by
  have h (x : ℕ) (p : 0 < x) (q : k ≤ x^2) : (k/x)^2 ≤ k := by
    have le : k/x ≤ x := Nat.div_le_of_le_mul (by simpa [sq] using q)
    rw [sq]
    exact (Nat.mul_le_mul_left _ le).trans (Nat.div_mul_le_self k x)
  rcases e with ⟨a,b,c,d⟩
  exact ⟨h _ (by dsimp at a; omega) c,h _ b d⟩

end Erdos1189BBMST
