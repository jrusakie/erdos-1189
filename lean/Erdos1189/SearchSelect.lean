import Erdos1189.SearchHarvest
import Mathlib.Data.List.MinMax
namespace Erdos1189.Search
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t M : List Index} {H : Finset Index} {P : Collection}

/-! Select one violation of minimum support or certify there is none.
The machine tests a proposed word against the printed keys only. -/

variable [DecidableEq R] {w : Index → R} {f : ℕ → List ℕ}

def bill (r : ℕ) (M : List Index) (w : Index → R) (e : Index) :=
  ((M.filter (fun b => decide (fits r (b.support ∪ e.support) e b))).map w).sum

omit [DecidableEq R] in
theorem bill_due (m : listsAll M w) : bill r M w e = amountDue r w e := by
  classical
  rw [bill,←List.sum_toFinset _ (m.1.filter _),←payout m]
  apply Finset.sum_congr _ (by intros; rfl)
  ext b
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_filter]
  rw [and_congr_right_iff]
  intro _
  constructor
  · intro j i
    by_cases v : i ∈ b.support ∪ e.support
    · exact j i v
    rw [mem_union,not_or] at v
    simp [Finsupp.notMem_support_iff.mp v.1,Finsupp.notMem_support_iff.mp v.2]
  exact fun q i _ => q i

def candidates (P : Collection) (L k r : ℕ) (M : List Index) (w : Index → R)
    (f : ℕ → List ℕ) (u : List ℕ) :=
  (harvest R P L r M f u).filter fun b =>
    decide (eligible P L k b ∧ bill r M w b ≠ target R b)

def select (P : Collection) (L k r : ℕ) (M : List Index) (w : Index → R)
    (f : ℕ → List ℕ) (u : List ℕ) :=
  (candidates P L k r M w f u).argmin (fun b => b.support.card)

def errorAt (P : Collection) (L k r : ℕ) (w : Index → R)
    (f : ℕ → List ℕ) (u : List ℕ) (e : Index) :=
  e ∈ spells f u ∧ eligible P L k e ∧ amountDue r w e ≠ target R e

theorem good (m : listsAll M w) (g : e ∈ candidates P L k r M w f u) :
    errorAt P L k r w f u e := by
  obtain ⟨a,z⟩ := List.mem_filter.mp g
  rw [decide_eq_true_eq,bill_due m] at z
  exact ⟨legal a,z⟩

theorem any (d : u.Nodup) (m : listsAll M w) (g : errorAt P L k r w f u e) :
    ∃ b ∈ candidates P L k r M w f u, b.support.card = e.support.card := by
  obtain ⟨b,t,a,c,n⟩ := cheaper (y:=0) (r:=r) d m g.1 (by simp)
    (by rw [add_zero]; exact g.2.1)
    (by rw [add_zero,Adaptive.shortfall,sub_ne_zero]; exact Ne.symm g.2.2)
  rw [add_zero] at a
  rw [add_zero,add_zero] at c
  rw [add_zero,Adaptive.shortfall,sub_ne_zero] at n
  exact ⟨b,List.mem_filter.mpr ⟨t,by rw [decide_eq_true_eq,bill_due m]; exact ⟨a,n.symm⟩⟩,c⟩

theorem stop (d : u.Nodup) (m : listsAll M w) (t : select P L k r M w f u = none) :
    ∀ e, ¬errorAt P L k r w f u e := by
  intro e g
  obtain ⟨b,q,_⟩ := any d m g
  rw [List.argmin_eq_none.mp t] at q
  exact List.not_mem_nil q

theorem least (d : u.Nodup) (m : listsAll M w) (t : select P L k r M w f u = some e) :
    errorAt P L k r w f u e ∧ ∀ b, errorAt P L k r w f u b → e.support.card ≤ b.support.card := by
  unfold select at t
  refine ⟨good m (List.argmin_mem t),fun b g => ?_⟩
  obtain ⟨c,q,a⟩ := any d m g
  exact le_trans (List.le_of_mem_argmin (f:=fun a : Index => a.support.card) q t) a.le

end Erdos1189.Search
