import Erdos1189.DialMotion
import Erdos1189.ProfilePair
namespace Erdos1189.Barrier.Dial
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
open Erdos1189.Box Erdos1189.Low
noncomputable section
open scoped Classical
variable {K R : Type} [Field K] [Field R] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {ξ : K} {P : Collection}

/-! A scale-free obstruction at a linear ceiling. -/

open Transport Transport.Direct

theorem measure (y : 576 ≤ k) :
    ∃ p, p.Prime ∧ 7 ≤ p ∧ 2*p*p ≤ k ∧ Nat.sqrt k / 8 ≤ p-2 := by
  have t : 24 ≤ Nat.sqrt k := (Nat.le_sqrt.mpr (by omega))
  obtain ⟨p,q,u,v⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.sqrt k / 4) (by omega)
  have f : 2*p ≤ Nat.sqrt k := by omega
  exact ⟨p,q,by omega,(Nat.mul_le_mul f (by omega : p ≤ Nat.sqrt k)).trans (Nat.sqrt_le _),by omega⟩

theorem growing (y : 576 ≤ k) (t : k ≤ x) (g : Global.adequate k x r) :
    Nat.sqrt k / 8 ≤ r := by
  obtain ⟨p,q,a,s,b⟩ := measure y
  obtain ⟨P,w,h⟩ := g
  exact b.trans (threshold q a s (s.trans t) h)

theorem minimum (y : 576 ≤ k) {w : Index → FieldAt k} (h : caseFile k x r P w) :
    Nat.sqrt k / 8 ≤ r :=
  growing y (le_trans (Nat.le_succ _) (size_lower (single h).2.1)) ⟨_,_,h.1⟩

theorem survivor (z : Positive k P) (i : IsIrreducibleCoveringSet A) (s : T ⊂ A) :
    free P T := by
  apply conflicts_free.mpr
  rintro ⟨C,m,g⟩
  exact i.2 _ s (g.cover (z C m).1 (fun j t => i.1.1 j (s.1 t)))

theorem survives_core (q : p.Prime) (a : 7 ≤ p) (s : 2*p*p ≤ k) (v : 2*p*p ≤ x)
    (z : Positive k P) : hand p ⊆ Profile.core k x ∧ free P (hand p) :=
  ⟨(proper_subset q a).1.trans (Profile.kept (irreducible q a) ((small q a).trans s)
    (fun i m => (limit q a i m).trans v)),
    survivor z (irreducible q a) (proper_subset q a)⟩

end
end Erdos1189.Barrier.Dial
