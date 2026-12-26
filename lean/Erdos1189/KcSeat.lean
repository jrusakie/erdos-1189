import Erdos1189.KcRows

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

def pairs (L : Ink) (p q : ℕ) : Links :=
  (L.map (fun x => (x p,x q))).toFinset

theorem pair_mem {L : Ink} {p q i j : ℕ} :
    (i,j) ∈ pairs L p q ↔ ∃ x ∈ L, x p = i ∧ x q = j := by simp [pairs]

theorem pairs_card (L : Ink) (p q : ℕ) : (pairs L p q).card ≤ L.card := by
  simpa [pairs] using Multiset.toFinset_card_le (L.map fun x => (x p,x q))

abbrev Gate := Option ℕ

def positions (t : Dc.Data) : Finset Gate :=
  insert none (t.M.image some)

@[simp] theorem main_mem (t : Dc.Data) : none ∈ positions t := mem_insert_self ..

@[simp] theorem test_mem {t : Dc.Data} {q : ℕ} : some q ∈ positions t ↔ q ∈ t.M := by
  simp [positions]

theorem count_positions (t : Dc.Data) : (positions t).card = t.M.card + 1 := by
  rw [positions,card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective ℕ)]

def Selector.gate (a : Selector) : Gate → ℕ
  | none => a.H
  | some q => a.Hq q

namespace Script

variable (m : Script) (t : Dc.Data) (a : Selector)

def F (i : ℕ) := pairs (m.forbid i) a.Z (a.U i)
def G (q i : ℕ) := pairs (m.share i q) (a.U i) q
def T (q k : ℕ) := pairs (atLetter (m.trial q).test (a.Hq q) k) a.Z q
def V (q k : ℕ) := openAt (m.trial q).reg (a.Hq q) a.Z k
def R (q k : ℕ) := openAt (m.trial q).marker (a.Hq q) q k
def W (k : ℕ) := openAt m.zmain a.H a.Z k
def letters (k q : ℕ) := openAt (m.marker q) a.H q k

def link : Gate → Ink
  | none => m.hub
  | some q => m.check q

def seat (l : ℕ) (j : Gate) := openAt (m.link j) a.L (a.gate j) l

def used : Gate → Ink
  | none => m.zmain + (∑ q ∈ t.M, m.marker q) + ∑ v ∈ t.V, m.core.gates v
  | some q => (m.trial q).reg + (m.trial q).marker + (m.trial q).test

def Dark (j : Gate) (k : ℕ) := k ∉ projected (m.used t j) (a.gate j)
def Heavy (l : ℕ) (j : Gate) := 2 * (m.seat a l j).card < a.gate j

def Permit (z : ℕ) (w : Word) (j : Gate) (k : ℕ) : Prop :=
  match j with
  | none => z ∈ m.W a k ∧ ∀ q ∈ t.M, w q ∈ m.letters a k q
  | some q => z ∈ m.V a q k ∧ w q ∈ m.R a q k ∧ (z,w q) ∉ m.T a q k

end Script

structure Shared (t : Dc.Data) (a : Selector) (m : Script) (z : ℕ) (u w : Word) : Prop where
  reg : z < a.Z
  us : ∀ i ∈ range t.V.card, u i < a.U i ∧ (z,u i) ∉ m.F a i
  markers : ∀ q ∈ t.M, w q < q ∧ ∀ i ∈ range t.V.card, (u i,w q) ∉ m.G a q i

variable {t : Dc.Data} {a : Selector} {m : Script} {q k l : ℕ} {j : Gate}

theorem Checks.link (pay : Checks t a m) (hj : j ∈ positions t) :
    (m.link j).card ≤ a.gate j - 1 := by
  cases j with
  | none => exact pay.hub
  | some q => exact pay.check q (test_mem.mp hj)

theorem Checks.light (pay : Checks t a m) (ht : Sound t a) (hj : j ∈ positions t) :
    2 * (m.used t j).card < a.gate j := by
  cases j with
  | none =>
    simp only [Script.used,Multiset.card_add,Multiset.card_sum]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.add_le_add
      (Nat.add_le_add pay.zmain (sum_le_sum pay.main)) (sum_le_sum pay.core.doors))) ht.main_room
  | some q =>
    have hq := test_mem.mp hj
    simp only [Script.used,Multiset.card_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.add_le_add
      (Nat.add_le_add (pay.reg q hq) (pay.marker q hq)) (pay.test q hq))) (ht.test_room q hq)

theorem Checks.open_seat (pay : Checks t a m) (ht : Sound t a) (hj : j ∈ positions t) (l : ℕ) :
    (m.seat a l j).Nonempty :=
  openAt_some (lt_of_le_of_lt (pay.link hj) (Nat.sub_lt
    (lt_of_le_of_lt (Nat.zero_le _) (pay.light ht hj)) (by decide))) _ _

theorem Checks.dark (pay : Checks t a m) (ht : Sound t a) (hj : j ∈ positions t)
    (low : ¬m.Heavy a l j) : ∃ k ∈ m.seat a l j, m.Dark t a j k :=
  outside_heavy (Nat.le_of_not_gt low) (pay.light ht hj) (a.gate j)

theorem Checks.unique (pay : Checks t a m) (hj : j ∈ positions t) {l' : ℕ}
    (l1 : m.Heavy a l j) (l2 : m.Heavy a l' j) : l = l' := by
  by_contra ne
  have x := atLetter_exclusive (m.link j) a.L ne
  have := pay.link hj
  have := openAt_card (m.link j) a.L (a.gate j) l
  have := openAt_card (m.link j) a.L (a.gate j) l'
  unfold Script.Heavy Script.seat at *
  omega

theorem Script.Dark.free {x : Word} (h : m.Dark t a j k) (hx : x ∈ m.used t j) :
    x (a.gate j) ≠ k := fun eq => h (projected_mem.mpr ⟨x,hx,eq⟩)

end
end Erdos1189.Dense.Kc
