import Erdos1189.ProfileOracle
namespace Erdos1189.Profile
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open Transport Transport.Direct
variable {y : ℕ} {w : Index → FieldAt k} {F : Collection}
variable {f : ℕ → Mask} {Q : Mask → Prop} [DecidablePred Q] {B : Raw R} {M : List Index}
    {G : Mask} {y₀ : Index}

/-! Achieve the generator-based round bound with implicit pivots.
The first scan seeks the lowest free winner. The second uses the
opposite order to spend one new shorter generator. -/

def lowest (k x r : ℕ) (P : Collection) :=
  Scalar.trim (feasible k x r (free P) (recipient P)) ((pool x).sort (· ≥ ·)) (pool x)

def strongest (k x r : ℕ) (A : Mask) :=
  Scalar.trim (feasible k x r (toTarget A) (donor A)) ((pool x).sort (· ≤ ·)) (pool x)

theorem identical (d : respects f Q) (h : Down Q) (a : Global.adequate k x r)
    (u : List ℕ) (D : Mask) :
    Scalar.trim (feasible k x r Q f) u D = Scalar.trim (possible Q (Row.stock k x)) u D := by
  induction u generalizing D with
  | nil => rfl
  | cons i u ih =>
    rw [Scalar.trim,Scalar.trim]
    have t := feasible_iff d h a (D.erase i)
    by_cases v : feasible k x r Q f (D.erase i)
    · rw [ite_eq_left v,ite_eq_left (t.mp v),ih]
    rw [ite_eq_right v,ite_eq_right (mt t.mpr v),ih]

theorem low_eq (a : Global.adequate k x r) (P : Collection) :
    lowest k x r P = Row.lowest (Row.stock k x) P (pool x) :=
  identical (recipients P) (free_down P) a _ _

theorem precursor_eq (a : Global.adequate k x r) (S : Mask) :
    strongest k x r S = Row.strongest (Row.stock k x) S (pool x) :=
  identical (donors S) (target_down S) a _ _

def learn (k x r : ℕ) : ℕ → Collection → Trace
  | 0,P => (P,none,0)
  | n+1,P =>
    if feasible k x r (free P) (recipient P) (pool x) then
      let A := lowest k x r P
      if A.card = k then (P,some A,1)
      else extra (learn k x r n (insert (strongest k x r A) P))
    else (P,none,1)

theorem agrees (a : Global.adequate k x r) (n : ℕ) (P : Collection) :
    learn k x r n P = Row.learn (Row.stock k x) k (pool x) n P := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    rw [learn,Row.learn]
    have t := ask_iff (recipients P) (free_down P) a
    by_cases v : feasible k x r (free P) (recipient P) (pool x)
    · rw [ite_eq_left v,ite_eq_left (t.mp v)]
      simp only [low_eq a,precursor_eq a,ih]
    rw [ite_eq_right v,ite_eq_right (mt t.mpr v)]

def inspect (k x r : ℕ) := learn k x r (2^x+1) ∅

theorem equation (a : Global.adequate k x r) :
    inspect k x r = assessRows k x := agrees a _ _

theorem rounds (a : Global.adequate k x r) (y : Transport.Represents k x F) :
    (inspect k x r).1 ⊆ short k F ∧ Reached k x (inspect k x r).2.1 ∧
      (inspect k x r).2.2 = (inspect k x r).1.card + 1 := by
  rw [equation a]
  exact Row.rounds y

end Erdos1189.Profile
