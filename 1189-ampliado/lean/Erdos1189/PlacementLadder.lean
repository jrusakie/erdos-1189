import Erdos1189.PlacementStrip
/-! Read relative phases by a telescoping product of short shifts. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}

open Grid Phase
variable {L : ℕ} {ξ : K} {f g : Choice}


variable {P Q : ℕ → Index}

theorem Ladder.sub (o : Ladder L U i P) (n : ℕ) : (P n).support ⊆ U :=
  (o.1 n).1.trans (erase_subset ..)

theorem Ladder.lower (o : Ladder L U i P) (n : ℕ) : Square U (P n) :=
  ⟨o.sub n,(o.1 n).2⟩

theorem Ladder.upper (o : Ladder L U i P) (w : i ∈ U) (n : ℕ) :
    Square U (P n + step i 1) := by
  refine ⟨by rw [plus_support,step_support Nat.one_pos]
             exact union_subset (o.sub n) (singleton_subset_iff.mpr w),fun j => ?_⟩
  rw [Finsupp.add_apply]
  by_cases e : i = j
  · subst j
    have z : i ∉ (P n).support := fun m => (mem_erase.mp ((o.1 n).1 m)).1 rfl
    rw [Finsupp.notMem_support_iff.mp z,step_at,zero_add]
  rw [step_off e,add_zero]
  exact (o.1 n).2 j

theorem Square.isShort (s : Square U b) : Short U b :=
  ⟨s.1,fun i => (s.2 i).trans (by decide)⟩

theorem Ladder.adjacent (o : Ladder L U i P) (w : i ∈ U) (n : ℕ) :
    Link L U (P (n+1)) (P n + step i 1) :=
  ⟨(o.lower _).isShort,(o.upper w n).isShort,by rw [load_add,load_step]; exact o.2 n⟩

theorem Ladder.load (o : Ladder L U i P) (n : ℕ) :
    Phase.load L (P n) ≡ Phase.load L (P 0) + n * (L/i) [MOD L] := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    refine (o.2 n).trans ?_
    rw [Nat.succ_mul,←add_assoc]
    exact ih.add_right _

theorem meet (u : Ladder L U i P) (v : Ladder L U j Q)
    (e : m * (L/i) = n * (L/j)) :
    Link L U (P m + Q 0) (Q n + P 0) := by
  refine ⟨together (u.lower _) (v.lower _),together (v.lower _) (u.lower _),?_⟩
  rw [load_add,load_add]
  refine ((u.load m).add_right _).trans (Nat.ModEq.trans ?_ ((v.load n).add_right _).symm)
  rw [e,add_right_comm,add_assoc,add_comm (load L (P 0)),add_right_comm (load L (Q 0))]



def edgeProduct (ρ : Index → Index → K) (P : ℕ → Index) (i n : ℕ) :=
  ∏ d ∈ range n, ρ (P (d+1)) (P d + step i 1)

def Known (L : ℕ) (ξ : K) (q : Placement L k U) (ρ : Index → Index → K) :=
  ∀ b c, Link L U b c → ρ b c = symbol L ξ q b c

variable {ρ : Index → Index → K} {q : Placement L k U}

theorem telescope (a : U.card = k) (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    (u : Ladder L U i P) (w : i ∈ U) (e : Known L ξ q ρ) (n : ℕ) :
    edgeProduct ρ P i n * sample L ξ q (P 0) * sample L ξ q (step i 1)^n =
      sample L ξ q (P n) := by
  induction n with
  | zero => simp [edgeProduct]
  | succ n ih =>
    have l := congrArg (fun x => x * sample L ξ q (step i 1)) ih
    rw [←sample_add] at l
    have d := sample_ne a p h q (u.upper w n).1
    rw [edgeProduct,prod_range_succ,e _ _ (u.adjacent w n),symbol,pow_succ]
    calc
      _ = (sample L ξ q (P (n+1)) / sample L ξ q (P n + step i 1)) *
          (edgeProduct ρ P i n * sample L ξ q (P 0) *
           sample L ξ q (step i 1)^n * sample L ξ q (step i 1)) := by
            rw [edgeProduct]
            ring
      _ = _ := by rw [l,div_mul_cancel₀ _ d]

end
end Erdos1189.Fibre
