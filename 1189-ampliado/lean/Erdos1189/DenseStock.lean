import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Multiset.Replicate

/-! Indexed multiplicities without labels. A marking may use a submultiset,
and every surviving copy can choose new residues independently. -/
namespace Erdos1189.Dense
open Finset
open scoped Classical
noncomputable section

abbrev Scope := Finset ℕ
abbrev Stock := Multiset Scope
abbrev Word := ℕ → ℕ
abbrev Loaded := Multiset (Scope × Word)
abbrev Goods := Multiset (Scope × ℕ)

def block (S : Scope) (d : ℕ) : Stock := Multiset.replicate d S
def Valid (x : Word) : Prop := ∀ p : ℕ, 0 < p → x p < p
def Match (S : Scope) (x y : Word) : Prop := ∀ p ∈ S, x p = y p
def Hit (R : Loaded) (x : Word) : Prop := ∃ r ∈ R, Match r.1 x r.2
def Covers (R : Loaded) : Prop := ∀ x, Valid x → Hit R x
def Can (W : Stock) : Prop := ∃ R : Loaded, R.map Prod.fst ≤ W ∧ Covers R
def Needs (W : Stock) : Prop := ∀ R : Loaded, R.map Prod.fst ≤ W → Covers R → W ≤ R.map Prod.fst
def Critical (W : Stock) : Prop := Can W ∧ Needs W

def volume (S : Scope) := ∏ p ∈ S, p
def markers (l : ℕ) (f : ℕ → Scope) : Scope := (range l).biUnion f
def Markers (l : ℕ) (f : ℕ → Scope) : Prop :=
  (∀ i < l, 3 ≤ (f i).card) ∧
  ∀ i < l, ∀ j < l, i ≠ j → Disjoint (f i) (f j)

def Reads (l : ℕ) (f : ℕ → Scope) (S : Scope) : Prop :=
  ∀ i < l, 2 ≤ (S ∩ f i).card

def Upper (n : ℕ) (M S : Scope) : Prop :=
  S.Nonempty ∧ ∀ p ∈ S, Nat.Prime p ∧ (n < p ∨ p ∈ M)

def Fits (n : ℕ) (M : Scope) (N H : ℕ) (G : Goods) : Prop :=
  (G.map Prod.snd).Nodup ∧ ∀ r ∈ G, Upper n M r.1 ∧ r.2 ≤ H ∧
    ∃ t : ℕ, t ∣ N ∧ r.2 = volume r.1 * t

def ReadsLow (N : ℕ) (G : Goods) : Prop :=
  ∀ q : ℕ, Nat.Prime q → ∀ e : ℕ, q^e ∣ N → ∃ r ∈ G, q^e ∣ r.2

end
end Erdos1189.Dense
