import Erdos1189.Placement
/-! Quotient by simultaneous translations of the residues. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}

open Grid Phase
variable {L : ℕ} {ξ : K} {f g : Choice}


def advance (L z : ℕ) (S : Mask) (f : Choice) (i : ℕ) :=
  if i ∈ S then (f i+(L-z))%i else 0

def Related (p q : Placement L k U) := ∃ z ≤ L,
  q.val.1 = p.val.1 ∧ q.val.2 = advance L z p.val.1 p.val.2

abbrev Classes (L k : ℕ) (U : Mask) := Quot (Related (L:=L) (k:=k) (U:=U))

theorem rotate_solves (v : ∀ i ∈ U, i ∣ L) (p : 0 < L)
    (q : Placed L k U S f) (w : n ≤ L) : Placed L k U S (advance L n S f) := by
  refine ⟨q.inside,q.size,?_,fun i h => ite_eq_right h,?_⟩
  · intro i m
    rw [advance,ite_eq_left m]
    exact Nat.mod_lt _ (Nat.pos_of_dvd_of_pos (v _ (q.inside m)) p)
  intro x _
  obtain ⟨i,m,e⟩ := q.covers _ (mem_range.mpr (Nat.mod_lt (x+n) p))
  have g := v i (q.inside m)
  refine ⟨i,m,?_⟩
  rw [advance,ite_eq_left m,←e,Nat.mod_mod_of_dvd _ g,Nat.mod_add_mod,
    add_assoc,Nat.add_sub_of_le w,Nat.add_mod,Nat.mod_eq_zero_of_dvd g,add_zero,Nat.mod_mod]

def associated (v : ∀ i ∈ U, i ∣ L) (p : 0 < L)
    (q : Placement L k U) (w : n ≤ L) : Placement L k U :=
  ⟨(q.val.1,advance L n q.val.1 q.val.2),rotate_solves v p q.property w⟩

theorem same_class (v : ∀ i ∈ U, i ∣ L) (p : 0 < L)
    (q : Placement L k U) (w : n ≤ L) :
    (Quot.mk Related (associated v p q w) : Classes L k U) = Quot.mk Related q :=
  (Quot.sound (show Related q (associated v p q w) from ⟨n,w,rfl,rfl⟩)).symm

theorem class_finite (v : ∀ i ∈ U, i ∣ L) (p : 0 < L)
    (h : IsPrimitiveRoot ξ L) (r : First (Phase.marks L ξ) k U) : Finite (Classes L k U) := by
  have b := point_finite r
  have t : Finite (Placement L k U) := Finite.of_injective _ (write_inj (k:=k) v p h)
  exact Finite.of_surjective (Quot.mk (Related (L:=L) (k:=k) (U:=U))) Quot.mk_surjective

theorem unprojected (v : ∀ i ∈ U, i ∣ L) (p : 0 < L)
    (h : IsPrimitiveRoot ξ L) (r : First (Phase.marks L ξ) k U)
    (d : u.Nodup) (e : u.toFinset = U) (m : k ≤ n) :
    dropRank (window K ↥(range L) k (n+1) u) (relations (Phase.marks L ξ) k n u) =
      Nat.card (Placement L k U) := by
  subst U
  have l : Nonempty ↥(range L) := ⟨⟨0,mem_range.mpr p⟩⟩
  rw [number (marks_nonzero (h.ne_zero p.ne') L) r d m]
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨write_inj v p h, write_surj v p h r⟩)).symm

end
end Erdos1189.Fibre
