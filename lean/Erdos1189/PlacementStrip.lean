import Erdos1189.PlacementFrequency
/-! Essential rows force a progression of subset sums with arbitrary starting point. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}

open Grid Phase
variable {L : ℕ} {ξ : K} {f g : Choice}


open Row

def Ladder (L : ℕ) (U : Mask) (i : ℕ) (T : ℕ → Index) :=
  (∀ n, Square (U.erase i) (T n)) ∧
  ∀ n, load L (T (n+1)) ≡ load L (T n) + L/i [MOD L]

theorem square_set (S : Mask) : Square S (stepAll S) :=
  ⟨by rw [stepAll_set],fun i => by rw [stepAll_at]; split <;> decide⟩

theorem residue_expansion (L : ℕ) (ξ : K) (S : Mask) (t : ℕ → K) (z : ℕ) :
    residueProduct L ξ S t z =
      ∑ D ∈ S.powerset, (ξ ^ load L (stepAll D)) ^ z * ∏ i ∈ D, t i := by
  rw [residueProduct,prod_one_add]
  apply sum_congr rfl
  intro D _
  rw [prod_mul_distrib,←aggregate ξ z (square_set D).1]
  congr 1
  apply prod_congr rfl
  intro i m
  rw [stepAll_at,ite_eq_left m,pow_one]

theorem read_support (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    (e : coefficient L ξ (residueProduct L ξ S t) r ≠ 0) :
    ∃ b, Square S b ∧ load L b ≡ r [MOD L] := by
  simp only [coefficient,residue_expansion,mul_sum,←mul_assoc] at e
  rw [sum_comm] at e
  obtain ⟨D,s,j⟩ := exists_ne_zero_of_sum_ne_zero e
  refine ⟨stepAll D,⟨(square_set D).1.trans (mem_powerset.mp s),(square_set D).2⟩,?_⟩
  by_contra v
  rw [←sum_mul,wave p h v,zero_mul] at j
  exact j rfl

theorem ladder (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    (a : First (Phase.marks L ξ) k U) (v : Fits (Phase.marks L ξ) k U S t)
    (s : i ∈ S) : ∃ T, Ladder L S i T := by
  obtain ⟨z,w,o⟩ := private_hit a v s
  let f := residueProduct L ξ (S.erase i) t
  have n := h.ne_zero p.ne'
  have l : f z.val ≠ 0 :=
    (residue_ne n).mpr fun j m => o j (mem_erase.mp m).2 (mem_erase.mp m).1
  obtain ⟨r,g⟩ := frequency p h z.property l
  have b (x : ℕ) (m : x ∈ range L) (y : f x ≠ 0) : (ξ^(L/i))^x = (ξ^(L/i))^z.val := by
    obtain ⟨j,l,e⟩ := v.hits ⟨x,m⟩
    by_cases q : j = i
    · subst j
      exact inv_inj.mp (neg_inj.mp (show letter L ξ x i = letter L ξ z.val i from e.symm.trans w))
    exact False.elim ((residue_ne n).mp y _ (mem_erase.mpr ⟨q,l⟩) e)
  have e (j : ℕ) : coefficient L ξ f (r+j*(L/i)) ≠ 0 := by
    induction j with
    | zero => simpa only [zero_mul,add_zero] using g
    | succ j ih =>
      rw [Nat.succ_mul,←add_assoc]
      exact step_frequency n ih b
  choose T o c using fun j => read_support p h (e j)
  refine ⟨T,o,fun j => (c (j+1)).trans ?_⟩
  rw [Nat.succ_mul,←add_assoc]
  exact ((c j).add_right _).symm

end
end Erdos1189.Fibre
