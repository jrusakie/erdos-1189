import Erdos1189.SearchCompact
namespace Erdos1189.Search
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t M : List Index} {H : Finset Index} {P : Collection}

/-! Each test of a continuation is linear in at most M.length + 1 coordinates.
The extra coordinate tests the inhomogeneous term at the origin. -/

def fits (r : ℕ) (D : Mask) (e b : Index) :=
  ∀ i ∈ D, b i ≤ r ∧ b i ≤ e i ∧ e i ≤ b i + 1

instance (r : ℕ) (D : Mask) (e b : Index) : Decidable (fits r D e b) := by
  unfold fits; infer_instance

def code (b : Index) := Span.put 0 1 b

theorem code_nonzero (b : Index) : code b ≠ 0 := by
  intro t
  have g := congrArg (fun c : Index => c 0) t
  simp [code,put_eq] at g

theorem code_inj : Function.Injective code := by
  intro a b g
  simp [code,put_eq] at g
  exact g

def signal (R : Type) [Field R] (r : ℕ) (D : Mask) (M : List Index) (e : Index) : Raw R :=
  (0,target R e) :: ((M.filter (fun b => decide (fits r D e b))).map fun b => (code b,1))

noncomputable section
open scoped Classical

variable {w : Index → R} {y : Index}

def rest (r : ℕ) (D : Mask) (y b : Index) :=
  ∀ i ∉ D, b i ≤ r ∧ b i ≤ y i ∧ y i ≤ b i + 1

theorem splits (s : e.support ⊆ D) (t : Disjoint y.support D) :
    shape r (e+y) b ↔ fits r D e b ∧ rest r D y b := by
  have o : ∀ i ∈ D, y i = 0 := fun _ m => Finsupp.notMem_support_iff.mp
    (fun p => disjoint_left.mp t p m)
  have p : ∀ i ∉ D, e i = 0 := fun _ m => Finsupp.notMem_support_iff.mp
    (fun q => m (s q))
  constructor
  · intro j
    exact ⟨fun i m => by simpa [o i m] using j i,fun i m => by simpa [p i m] using j i⟩
  rintro ⟨a,c⟩ i
  by_cases m : i ∈ D
  · simpa [o i m] using a i m
  simpa [p i m] using c i m

def cost (w : Index → R) (r : ℕ) (D : Mask) (y t : Index) :=
  if t = 0 then target R y else
    if rest r D y (Function.invFun code t) then -w (Function.invFun code t) else 0

theorem cost_sum (w : Index → R) (r : ℕ) (D : Mask) (y : Index) (M : List Index) :
    price (cost w r D y) (readOver (RingHom.id R) Unit (M.map fun b => (code b,1))) =
      -((M.filter (fun b => decide (rest r D y b))).map w).sum := by
  induction M with
  | nil => simp [readOver]
  | cons b M ih =>
    rw [List.map_cons,readOver,map_add,map_smul,price_cell,ih]
    by_cases q : rest r D y b
    · simp [cost,code_nonzero,Function.leftInverse_invFun code_inj b,q,add_comm]
    simp [cost,code_nonzero,Function.leftInverse_invFun code_inj b,q]

theorem origin (R : Type) [Field R] (e y : Index) : target R e * target R y = target R (e+y) := by
  have q : e+y = 0 ↔ e = 0 ∧ y = 0 := by
    rw [←Finsupp.support_eq_empty,plus_support,union_eq_empty]
    simp
  by_cases z : e = 0
  · simp [target,z]
  simp [target,q,z]

def listsAll (M : List Index) (w : Index → R) :=
  M.Nodup ∧ ∀ b, w b ≠ 0 → b ∈ M

theorem payout (t : listsAll M w) (r : ℕ) (e : Index) :
    ∑ b ∈ M.toFinset.filter (shape r e), w b = amountDue r w e := by
  rw [amountDue,←List.sum_toFinset _ (neighbors_distinct r e)]
  apply sum_subset
  · intro b m
    exact List.mem_toFinset.mpr (mem_neighbors.mpr (mem_filter.mp m).2)
  intro b g v
  by_contra f
  exact v (mem_filter.mpr ⟨List.mem_toFinset.mpr (t.2 b f),
    mem_neighbors.mp (List.mem_toFinset.mp g)⟩)

theorem value (m : listsAll M w) (s : e.support ⊆ D) (t : Disjoint y.support D) :
    price (cost w r D y) (readOver (RingHom.id R) Unit (signal R r D M e)) =
      Adaptive.shortfall r w (e+y) := by
  rw [signal,readOver,map_add,map_smul,price_cell,cost_sum,
    RingHom.id_apply,smul_eq_mul,show cost w r D y 0 = target R y by simp [cost],
    origin,Adaptive.shortfall,sub_eq_add_neg,←payout m,
    ←List.sum_toFinset _ ((m.1.filter _).filter _)]
  congr 3
  ext b
  simp [splits s t,and_comm]

end

end Erdos1189.Search
