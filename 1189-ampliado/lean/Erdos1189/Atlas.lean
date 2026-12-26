import Erdos1189.Basis
import Erdos1189.Retain

/-! A purely arithmetic certificate of loss of a size.
Computing all possible heights below a successful cutoff needs only
one list of generators and a sequence of divisor and matching operations. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C S : Mask} {d x k : ℕ} {F : Collection}

def top (k x : ℕ) :=
  pivots (range (period (pool x))) (pool x) k (threshold k) (cuts (width k))

private theorem via_table {T : ℕ} {J : Finset Cut} (r : Retains F
    (portfolio (range (period (pool x))) (pool x) k T J)) : Represents k x F := by
  have good : ∀ d ∈ pool x, 1 < d := fun _ h => (mem_Icc.mp (mem_filter.mp h).1).1
  constructor
  · intro A h
    obtain ⟨sub,cap,p⟩ := dichotomy.mp (r.1 h)
    exact ⟨(period_iff good sub).mp p,cap,fun d hd => (mem_Icc.mp (mem_filter.mp (sub hd)).1).2⟩
  · rintro A ⟨c,cap,bnd⟩
    obtain ⟨B,hb,ir⟩ := reduce_to_irreducible c
    have sb := pool_mem ir (fun d hd => bnd _ (hb hd))
    obtain ⟨C,cb,hc⟩ := r.2 B (dichotomy.mpr
      ⟨sb,(card_le_card hb).trans cap,(period_iff good sb).mpr ir.1⟩)
    exact ⟨C,hc,sub_leads (cb.trans hb)⟩

theorem at_top (k x : ℕ) : Represents k x (top k x) := by
  unfold top
  exact via_table (pivots_retains (fun _ h =>
    Nat.zero_lt_one.trans (mem_Icc.mp (mem_filter.mp h).1).1))

def tips (k : ℕ) (F : Collection) := (basis F).filter fun A => A.card = k

theorem Represents.present (r : Represents k x F) :
    (tips k F).Nonempty ↔ ∃ z ∈ largestModulus k, z ≤ x := by
  constructor
  · rintro ⟨A,m⟩
    obtain ⟨ab,ac⟩ := mem_filter.mp m
    have ir := r.critical ab
    have hg := isGreatest_max' A ir.1.nonempty
    exact ⟨_,⟨A,ir,ac,hg⟩,(r.trim.1 A ab).2.2 _ hg.1⟩
  · rintro ⟨z,⟨A,ir,c,g⟩,le⟩
    obtain ⟨B,m,h⟩ := r.trim.2 A ⟨ir.1,c.le,fun _ hd => (g.2 hd).trans le⟩
    exact ⟨B,mem_filter.mpr ⟨m,(same_degree h ir (r.trim.1 B m).1).trans c⟩⟩

theorem Represents.rises (r : Represents k x F) (ir : IsIrreducibleCoveringSet A)
    (cap : A.card ≤ k) (e : ∀ d ∈ A, d ≤ x) :
    ∃ B ∈ basis F, B.card = A.card ∧ Leads B A ∧ IsIrreducibleCoveringSet B := by
  obtain ⟨B,b,h⟩ := r.trim.2 A ⟨ir.1,cap,e⟩
  exact ⟨B,b,same_degree h ir (r.critical b).1,h,r.critical b⟩

def roll (x : ℕ) (F : Collection) := descend x (basis F)

theorem Represents.roll (r : Represents k (x+1) F) :
    Represents k x (Transport.roll (x+1) F) := r.trim.down

/-- All potential surviving largest-size generators are blocked by shorter ones.
No further tests on assignments occur in this certificate. -/
def Blocked (k : ℕ) (G : Collection) := ∀ A ∈ G, A.card = k →
  ∃ B ∈ G, B.card < k ∧ Leads B A

instance (k G) : Decidable (Blocked k G) := by
  unfold Blocked
  infer_instance

theorem stop_iff (k : ℕ) (F : Collection) :
    Blocked k F ↔ ¬ (tips k F).Nonempty := by
  constructor
  · rintro h ⟨A,m⟩
    obtain ⟨af,degree⟩ := mem_filter.mp m
    obtain ⟨f,w⟩ := mem_basis.mp af
    obtain ⟨B,b,lt,g⟩ := h A f degree
    exact lt.not_ge (degree ▸ (w B b g).card)
  · intro n A m c
    obtain ⟨B,b,h⟩ := generate m
    have ne : B.card ≠ k := fun e => n ⟨_,mem_filter.mpr ⟨b,e⟩⟩
    exact ⟨B,(mem_basis.mp b).1,lt_of_le_of_ne (h.card.trans c.le) ne,h⟩

end Erdos1189.Transport
