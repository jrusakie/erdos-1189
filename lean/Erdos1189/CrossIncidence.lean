import Erdos1189.CrossSparse
namespace Erdos1189.Cross
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep Erdos1189.Adaptive
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
variable {A₀ B F V W : Raw R} {φ : R →+* K} {z : R}

/-! Incidence evaluations take time proportional to the sparsity,
without first expanding either a full row or a full column. -/

def tick (R : Type) [Field R] (r : ℕ) (e b : Index) : R :=
  if Search.fits r (b.support ∪ e.support) e b then 1 else 0

def byCol (r : ℕ) (e : Index) (B : Raw R) := dot (tick R r e) B
def byRow (r : ℕ) (b : Index) (B : Raw R) := dot (fun e => tick R r e b) B

theorem tick_iff :
    Search.fits r (b.support ∪ e.support) e b ↔ shape r e b := by
  constructor
  · intro j i
    by_cases v : i ∈ b.support ∪ e.support
    · exact j i v
    rw [mem_union,not_or] at v
    simp [Finsupp.notMem_support_iff.mp v.1,Finsupp.notMem_support_iff.mp v.2]
  exact fun q i _ => q i

theorem tick_at (R : Type) [Field R] (r : ℕ) (e b : Index) :
    tick R r e b = if b ∈ (neighbors r e).toFinset then 1 else 0 := by
  by_cases q : shape r e b <;> simp [tick,mem_neighbors,tick_iff,q]

theorem charge (r : ℕ) (e : Index) (B : Raw R) :
    byCol r e B = amountDue r (weight B) e := by
  rw [amountDue,←List.sum_toFinset _ (neighbors_distinct r e)]
  change _ = ∑ i ∈ (neighbors r e).toFinset, amount i B
  induction B with
  | nil => simp [byCol,dot_nil,amount]
  | cons p B ih =>
    rcases p with ⟨b,t⟩
    rw [show byCol r e ((b,t)::B) = t * tick R r e b + byCol r e B from rfl,ih,tick_at]
    simp [amount,sum_add_distrib]

def along (S : Mask) (r : ℕ) (b : Index) :=
  b.support = S ∧ ∀ i, b i ≤ r

def atSupport (S : Mask) (k r : ℕ) (e : Index) :=
  e ∈ ledger S k r ∧ e.support = S

theorem reversed (x : atSupport S k r e) (l : along S r b) :
    shape r e b ↔ shape r b (corner e S) := by
  have a : ∀ i ∈ S, e i ≠ 0 := fun _ h => Finsupp.mem_support_iff.mp (by rwa [x.2])
  have t : ∀ i ∉ S, e i = 0 := fun _ h => Finsupp.notMem_support_iff.mp (by rwa [x.2])
  have u : ∀ i ∉ S, b i = 0 := fun _ h => Finsupp.notMem_support_iff.mp (by rwa [l.1])
  constructor <;> intro h i <;> by_cases q : i ∈ S
  · have := h i
    have := a i q
    rw [corner_at,ite_eq_left q]
    omega
  · simp [corner_at,t i q,u i q,q]
  · have y := h i
    rw [corner_at,ite_eq_left q] at y
    have := a i q
    exact ⟨l.2 i,by omega⟩
  simp [t i q,u i q]

def mirror (S : Mask) (B : Raw R) : Raw R := B.map fun p => (corner p.1 S,p.2)

theorem reflection (x : confined (atSupport S k r) B) (l : along S r b) :
    byRow r b B = byCol r b (mirror S B) := by
  apply congrArg List.sum
  rw [mirror,List.map_map]
  apply List.map_congr_left
  intro u m
  have a := x _ (List.mem_map_of_mem m)
  by_cases q : shape r b (corner u.1 S) <;> simp [tick,tick_iff,reversed a l,q]

end Erdos1189.Cross
