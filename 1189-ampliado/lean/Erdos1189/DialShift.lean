import Erdos1189.DialProfile
import Erdos1189.SignedMinimum
namespace Erdos1189.Barrier.Dial
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
open Erdos1189.Box Erdos1189.Low
noncomputable section
open scoped Classical
variable {K R : Type} [Field K] [Field R] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {ξ : K} {P : Collection}

/-! A relation with nonzero origin on a subpool precludes signed
vouchers on the ambient pool, provided the subpool is permitted. -/

variable {Q : Mask → Prop} [DecidablePred Q]

def pad (L k r : ℕ) (U : Mask) (l : Form K (period U)) : Form K L :=
  ∑ e ∈ ledger U k r, l (cell e []) • Finsupp.lapply (e,[])

theorem padded (L k r : ℕ) (U : Mask) (l : Form K (period U)) (e : Index) :
    pad L k r U l (cell e []) = if e ∈ ledger U k r then l (cell e []) else 0 := by
  rw [pad,LinearMap.sum_apply]
  by_cases a : e ∈ ledger U k r
  · rw [sum_eq_single_of_mem e a]
    · simp [cell,a]
    intro i _ z
    simp [cell,z]
  rw [ite_eq_right a]
  apply sum_eq_zero
  intro i m
  have z : i ≠ e := fun g => a (g ▸ m)
  simp [cell,z]

theorem extend_pass (v : ∀ i ∈ D, 1 < i) (s : U ⊆ D) (q : Down Q) (h : Q U)
    (l : Form K (period U)) (y : l (cell 0 []) ≠ 0)
    (a : ∑ e ∈ ledger U k r, l (cell e []) • vector K r e = 0) :
    pass K (period D) Q (table D k r) := by
  apply (screen_sep K Q _ (period D)).mpr
  refine ⟨pad _ k r U l,by rw [padded,ite_eq_left (origin_mem ..)]; exact y,?_,?_⟩
  · intro C m
    obtain ⟨b,n,rfl⟩ := List.mem_map.mp m
    have t := congrArg (fun w : Chain K Unit => w (b,[])) a
    rw [Finsupp.finsetSum_apply,Finsupp.zero_apply] at t
    rw [pad,LinearMap.sum_apply]
    refine Eq.trans ?_ t
    apply sum_congr rfl
    intro e z
    have d := sort_nodup D (· ≤ ·)
    have g : On (D.sort (· ≤ ·)).toFinset k r (period D) e := by
      rw [sort_toFinset]
      exact entry_iff.mp ((old_iff s v).mp z).1
    rw [LinearMap.smul_apply,Finsupp.smul_apply]
    exact congrArg (fun x => l (cell e []) • x) (transpose K _ d g n)
  intro e t
  rw [padded] at t
  by_cases j : e ∈ ledger U k r
  · exact q _ _ (entry_iff.mp j).1.1 h
  exact False.elim (t (ite_eq_right j))

theorem shift (v : ∀ i ∈ D, 1 < i) (s : U ⊆ D) (q : Down Q) (h : Q U)
    (l : Form ℂ (period U)) (y : l (cell 0 []) ≠ 0)
    (a : ∑ e ∈ ledger U k r, l (cell e []) • vector ℂ r e = 0) :
    ¬ Pattern.Signed (period D) k r D Q := by
  intro f
  have g := (screen_pass Q _ _).mpr (extend_pass v s q h l y a)
  exact Bool.false_ne_true (((Pattern.deadline (q _ _ (empty_subset _) h)).mp f).symm.trans g)

end
end Erdos1189.Barrier.Dial
