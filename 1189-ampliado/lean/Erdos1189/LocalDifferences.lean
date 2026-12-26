import Erdos1189.SignedWitness
/-! Mixed differences outside the permitted supports vanish. -/
namespace Erdos1189.Pattern
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {u v : List ℕ} {S T U D : Finset ℕ}
    {L k m i j n r d : ℕ} {b c : Index} {a g : ℕ → ℕ} {f p : Index → ℚ}

open Erdos1189.Phase Erdos1189.Row
variable {P : Finset ℕ → Prop} [DecidablePred P]


def vary (a : ℕ → ℕ) (D : Finset ℕ) (i : ℕ) := if i ∈ D then a i else 1

def mix (F : Finset ℕ → Chain ℚ Unit) (S : Finset ℕ) :=
  ∑ D ∈ S.powerset, ((-1:ℚ)^D.card) • F D

theorem irrelevant {F : Finset ℕ → Chain ℚ Unit} (m : i ∈ S)
    (e : ∀ D, F (insert i D) = F D) : mix F S = 0 := by
  let V := S.erase i
  have n : i ∉ V := notMem_erase _ _
  have g : insert i V = S := insert_erase m
  rw [mix,←g,sum_powerset_insert n]
  apply add_eq_zero_iff_eq_neg.mpr
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro T t
  rw [e,card_insert_of_notMem (fun y => n (mem_powerset.mp t y)),pow_succ,
    mul_neg_one,neg_smul,neg_neg]

def token (L : ℕ) (a : ℕ → ℕ) (T : Finset ℕ) : Chain ℚ Unit :=
  if L ∣ load L (trace a T) then cell (trace a T) [] else 0

def faces (k : ℕ) (U : Finset ℕ) (P : Finset ℕ → Prop) [DecidablePred P] :=
  (U.powerset.erase ∅).filter fun T => T.card ≤ k ∧ P T

theorem components (P : Finset ℕ → Prop) [DecidablePred P] (L k : ℕ)
    (U : Finset ℕ) (a : ℕ → ℕ) :
    subtotal L k U P a = ∑ T ∈ faces k U P, token L a T := by
  rw [subtotal,groups,filter_filter,faces,sum_filter,sum_filter]
  apply sum_congr rfl
  intro T _
  by_cases h : T.card ≤ k <;> by_cases q : P T <;> simp [h,q,token,trace_load]

theorem irrelevant_token (m : i ∉ T) (D : Finset ℕ) :
    token L (vary a (insert i D)) T = token L (vary a D) T := by
  have h : trace (vary a (insert i D)) T = trace (vary a D) T := by
    apply sum_congr rfl
    intro j n
    have e : j ≠ i := fun t => m (t ▸ n)
    simp [vary,e]
  rw [token,h,token]

theorem low_degree (a : ℕ → ℕ) (h : S.Nonempty)
    (q : ∀ T ∈ faces k U P, ¬ S ⊆ T) :
    mix (fun D => bill L k U P (vary a D)) S = 0 := by
  obtain ⟨i,m⟩ := h
  have g : mix (fun _ => cell 0 []) S = 0 := irrelevant m (fun _ => rfl)
  unfold mix at g ⊢
  simp only [bill,components,smul_sub,sum_sub_distrib,g,zero_sub,neg_eq_zero,smul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro T y
  obtain ⟨j,l,n⟩ := not_subset.mp (q T y)
  exact irrelevant (F:=fun D => token L (vary a D) T) l (irrelevant_token n)

end
end Erdos1189.Pattern
