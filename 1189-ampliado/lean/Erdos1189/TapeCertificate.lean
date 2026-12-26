import Erdos1189.TapeFault
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}

/-! Universal functional identities. The class of permitted marked sets
will subsequently be chosen to certify the minimum. -/

abbrev Quote (k : ℕ) := Index → FieldAt k
abbrev QuotientTable (k : ℕ) := Index → Index → Index → FieldAt k

variable {B : Mask → Prop} {R : QuotientTable k} {w q : Quote k}

def contribution (u : List ℕ) (B : Mask → Prop) (R : QuotientTable k)
    (e c z : Index) : FieldAt k :=
  if c.support ⊆ e.support ∧ B c.support then hits k u c z * R e c z else 0

def response (u : List ℕ) (B : Mask → Prop) (R : QuotientTable k) (e : Index) :=
  ∑ c ∈ opts token u, contribution u B R e c 0

def constantAlong (u : List ℕ) (r : ℕ) (B : Mask → Prop) (R : QuotientTable k) :=
  ∀ e ∈ opts (power r) u, ∀ c ∈ opts token u, ∀ z ∈ opts digit u,
    contribution u B R e c z = contribution u B R e c 0

def equation (u : List ℕ) (r : ℕ) (B : Mask → Prop) (w q : Quote k) (R : QuotientTable k) :=
  ∀ e ∈ opts (power r) u,
    amountDue r w e + response u B R e + fault k u.toFinset e * q e = target (FieldAt k) e

def equations (u : List ℕ) (r : ℕ) (B : Mask → Prop) (w q : Quote k) (R : QuotientTable k) :=
  constantAlong u r B R ∧ equation u r B w q R

theorem contributor (d : u.Nodup) (v : ∀ i ∈ u, 1 < i)
    (s : ∀ C, B C → C.card ≤ k) (a : constantAlong u r B R)
    (m : e ∈ opts (power r) u) (n : response u B R e ≠ 0) :
    ∃ C ⊆ e.support, B C ∧ IsCoveringSet C := by
  obtain ⟨c,f,g⟩ := exists_ne_zero_of_sum_ne_zero n
  have b : c.support ⊆ e.support ∧ B c.support := by
    by_contra t
    exact g (by simp [contribution,t])
  refine ⟨c.support,b.1,b.2,hits_cover d v f (s _ b.2) ?_⟩
  intro z y h
  have t := a e m c f z y
  rw [contribution,ite_eq_left b,h,zero_mul] at t
  exact g t.symm

theorem detects (h : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup)
    (a : equation u r B w q R) (t : S ⊆ u.toFinset)
    (size : S.card ≤ k) (c : IsCoveringSet S) :
    ∃ e ∈ opts (power r) u, e.support ⊆ S ∧ response u B R e ≠ 0 := by
  by_contra! p
  let K := FieldAt k
  let _ : NeZero (period u.toFinset : K) := ⟨by rw [v]; exact permitted k x⟩
  obtain ⟨ξ,η⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (period u.toFinset)
  let φ := algebraMap K (AlgebraicClosure K)
  apply no_origin_reader η (by rw [v]; exact proper k x) t c size r (price (fun i => φ (w i)))
  intro e m l
  obtain ⟨j,f⟩ := (ledger_iff h v d).mp m
  have b := a e j
  rw [p e j l,f,zero_mul,add_zero,add_zero] at b
  rw [read_neighbors]
  simp only [price_cell,←amount_map,b]
  exact target_map φ e

theorem obeys (h : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup)
    (s : ∀ C, B C → C.card ≤ k) (a : equations u r B w q R)
    (t : S ⊆ u.toFinset) (size : S.card ≤ k) (g : IsIrreducibleCoveringSet S) : B S := by
  obtain ⟨e,m,l,n⟩ := detects h v d a.2 t size g.1
  obtain ⟨C,j,b,c⟩ := contributor d (fun i z => proper k x i (v ▸ List.mem_toFinset.mpr z)) s a.1 m n
  have o := j.trans l
  have p : S ⊆ C := Classical.byContradiction fun y => g.2 _ ⟨o,y⟩ c
  exact Subset.antisymm o p ▸ b

end
end Erdos1189.Tape
