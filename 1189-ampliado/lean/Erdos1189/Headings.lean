import Erdos1189.Loss
/-! Union bounds over variable length lists of primes and subsets of marked primes. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Real
variable {k n i m r p : ℕ} {u a b d : ℝ}
variable {f : ℕ → ℕ} {H S T : Finset ℕ}

theorem partition_bound {ι : Type} [Fintype ι] {V : Shelf}
    (R : ι → Finset ℕ → Prop) (h : ∀ A ∈ V, ∃ i, R i A)
    (t : ∀ i, (V.filter (R i)).Nonempty → ((V.filter (R i)).card:ℝ) ≤ exp a)
    (u : (Fintype.card ι:ℝ) ≤ exp b) :
    (V.card:ℝ) ≤ exp (a+b) := by
  have g : V ⊆ univ.biUnion (fun i => V.filter (R i)) := by
    intro A m
    obtain ⟨i,q⟩ := h _ m
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨m,q⟩⟩
  have e := (card_le_card g).trans card_biUnion_le
  refine (Nat.cast_le.mpr e).trans ?_
  rw [Nat.cast_sum,exp_add,mul_comm (exp a)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right u (exp_pos a).le)
  rw [←nsmul_eq_mul,←card_univ,←sum_const]
  refine sum_le_sum fun i _ => ?_
  rcases (V.filter (R i)).eq_empty_or_nonempty with m|m
  · rw [m,card_empty,Nat.cast_zero]; exact (exp_pos a).le
  exact t _ m

def expand (w : Fin n → Fin (k+2)) (i : ℕ) :=
  if v : i < n then (w ⟨i,v⟩).val else 0

def Padded (f : ℕ → ℕ) (n : ℕ) := ∀ i, n ≤ i → f i = 0

theorem Route.word (h : Route k f n) (p : Padded f n) :
    ∃ w : Fin n → Fin (k+2), expand w = f := by
  refine ⟨fun i => ⟨f i,mem_range.mp (h.label i.isLt)⟩,?_⟩
  funext i
  unfold expand
  split
  · rfl
  next v => exact (p i (by omega)).symm

def flags (f : ℕ → ℕ) (n : ℕ) := ((range n).image f).powerset
def headline (k n : ℕ) := log ((k:ℝ)+1) + n*log ((k:ℝ)+2) + n*log 2

theorem flags_cost (f : ℕ → ℕ) (n : ℕ) :
    (Fintype.card ↥(flags f n):ℝ) ≤ exp (n*log 2) := by
  rw [Fintype.card_coe,flags,card_powerset,Nat.cast_pow,Nat.cast_ofNat,exp_nat_mul,
    exp_log (by norm_num)]
  exact pow_le_pow_right₀ (by norm_num) (card_image_le.trans_eq (card_range _))

theorem words_cost (k n : ℕ) :
    (Fintype.card (Fin n → Fin (k+2)):ℝ) ≤ exp (n*log ((k:ℝ)+2)) := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,exp_nat_mul,exp_log (by positivity)]
  push_cast
  exact le_rfl


theorem partition_take {ι : Type} [Fintype ι] {V : Shelf}
    (R : ι → Finset ℕ → Prop) (h : ∀ A ∈ V, ∃ i, R i A)
    (u : (Fintype.card ι:ℝ) ≤ exp b)
    (t : ∀ i, (V.filter (R i)).Nonempty → ((V.filter (R i)).card:ℝ) ≤ exp (a-b)) :
    (V.card:ℝ) ≤ exp a := by
  simpa only [sub_add_cancel] using partition_bound R h t u

def Heading (k r : ℕ) (a b u : ℝ) (n : ℕ) (f : ℕ → ℕ) (H A : Finset ℕ) :=
  Route k f n ∧ Padded f n ∧ H ∈ flags f n ∧
  Covered k r f H a b n (u - headline k n - ledger k f n) A

theorem decide_flags {V : Shelf} (l : 0 < log k) (v : 0 ≤ a) (z : ExtraBudget k r b)
    (h : ∀ A ∈ V, ∃ H, Heading k r a b u n f H A) :
    (V.card:ℝ) ≤ exp (u - log ((k:ℝ)+1) - n*log ((k:ℝ)+2)) := by
  apply partition_take (fun H : ↥(flags f n) => Heading k r a b u n f H.val)
      _ (flags_cost f n)
  · intro H j
    obtain ⟨A,m⟩ := j
    have e := (mem_filter.mp m).2.1
    have t := e.for_header (H:=H.val) (u:=u - headline k n - ledger k f n) l v z
      (V:=V.filter (Heading k r a b u n f H.val))
      (fun B y => (mem_filter.mp y).2.2.2.2)
    exact t.trans (exp_le_exp.mpr (by unfold headline; linarith))
  · intro A m
    obtain ⟨H,j⟩ := h _ m
    exact ⟨⟨H,j.2.2.1⟩,j⟩

theorem decide_words {V : Shelf} (l : 0 < log k) (v : 0 ≤ a) (z : ExtraBudget k r b)
    (h : ∀ A ∈ V, ∃ f H, Heading k r a b u n f H A) :
    (V.card:ℝ) ≤ exp (u - log ((k:ℝ)+1)) := by
  apply partition_take (fun w A => ∃ H, Heading k r a b u n (expand w) H A)
      _ (words_cost k n)
  · intro w _
    exact decide_flags (f:=expand w) l v z fun A t => (mem_filter.mp t).2
  · intro A m
    obtain ⟨f,H,j⟩ := h _ m
    obtain ⟨w,rfl⟩ := j.1.word j.2.1
    exact ⟨w,H,j⟩

theorem decide_length {V : Shelf} (l : 0 < log k) (v : 0 ≤ a) (z : ExtraBudget k r b)
    (h : ∀ A ∈ V, ∃ n f H, Heading k r a b u n f H A) :
    (V.card:ℝ) ≤ exp u := by
  have t : (Fintype.card (Fin (k+1)):ℝ) ≤ exp (log ((k:ℝ)+1)) := by
    rw [Fintype.card_fin,Nat.cast_succ,exp_log (by positivity)]
  apply partition_take (fun n : Fin (k+1) => fun A => ∃ f H, Heading k r a b u n.val f H A) _ t
  · intro n _
    exact decide_words (n:=n.val) l v z fun A t => (mem_filter.mp t).2
  · intro A m
    obtain ⟨n,f,H,j⟩ := h _ m
    exact ⟨⟨n,Nat.lt_succ_iff.mpr j.1.short⟩,f,H,j⟩

end
end Erdos1189.Refined
