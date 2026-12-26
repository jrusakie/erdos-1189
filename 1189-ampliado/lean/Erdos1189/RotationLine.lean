import Erdos1189.RotationDouble
import Mathlib.Data.Nat.Factors
namespace Erdos1189.Rotation
open Finset Erdos1189.Register Erdos1189.Grid
open Erdos1189.Orbit
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A : Finset ℕ} {a z g : ℕ → ℕ}
    {F : Machine K ℕ → Machine K ℕ} {M N : Machine K ℕ}

/-! Universal moves by progressively smaller periods. A list of
factors suffices, even if they are not pairwise coprime. -/

def line (S : Finset ℕ) (a : ℕ → ℕ) (r : ℕ) :=
  ∀ t : ℕ, success S (move a (r*t))

theorem first_line (s : S ⊆ u.toFinset) (a : ℕ → ℕ) :
    line S a (period u.toFinset) ↔ success S a := by
  constructor
  · intro l
    simpa [initial] using l 0
  rintro ⟨i,t,h⟩ n
  exact ⟨i,t,dvd_add h (dvd_mul_of_dvd_left (divides_period (s t)) n)⟩

theorem across (p r : ℕ) (q : 0 < p) :
    (∀ t < 2 ^ levels p, line S (addTo (fun _ => r) a t) (p*r)) ↔ line S a r := by
  have e (j h : ℕ) : move (addTo (fun _ => r) a j) (p*r*h) = move a (r*(j+p*h)) := by
    funext i
    simp only [addTo,move]
    ring
  constructor
  · intro g t
    have z := g (t%p) ((Nat.mod_lt t q).trans_le (covers_power _)) (t/p)
    rwa [e,Nat.mod_add_div] at z
  intro t j _ h
  rw [e]
  exact t _

def cosets (F : Machine K ℕ → Machine K ℕ) :
    List ℕ → Machine K ℕ → Machine K ℕ
  | [], M => M
  | p::w,M => cosets F w (double F M (fun _ => w.prod) (levels p))

theorem complete_line (f : faithful u k F) (s : S ⊆ u.toFinset) (b : S.card ≤ k)
    (t : ∀ i ∈ w, 0 < i)
    (q : ∀ a, evalAt M u S a = showBit K (line S a w.prod)) (a : ℕ → ℕ) :
    evalAt (cosets F w M) u S a = showBit K (covers S a) := by
  induction w generalizing M with
  | nil =>
    rw [cosets,q,List.prod_nil]
    simp only [line,one_mul,covers]
  | cons p w ih =>
    rw [cosets]
    apply ih (fun i l => t i (List.mem_cons_of_mem _ l))
    intro z
    simp only [List.prod_cons] at q
    rw [doubled f s b (fun j => line S (addTo (fun _ => w.prod) z j) (p*w.prod))
      (fun _ => q _) (levels p),across p _ (t _ List.mem_cons_self)]

def placement (F : Machine K ℕ → Machine K ℕ) (u : List ℕ) :=
  cosets F (period u.toFinset).primeFactorsList (start F)

theorem places (f : faithful u k F) (v : legal u) (s : S ⊆ u.toFinset)
    (b : S.card ≤ k) (a : ℕ → ℕ) :
    evalAt (placement F u) u S a = showBit K (covers S a) := by
  refine complete_line f s b (fun _ h => (Nat.prime_of_mem_primeFactorsList h).pos) ?_ a
  intro z
  rw [Nat.prod_primeFactorsList (period_ne v),first_line s,starting f s b]

end
end Erdos1189.Rotation
