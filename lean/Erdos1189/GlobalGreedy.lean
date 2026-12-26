import Erdos1189.TrimBoth
import Erdos1189.GlobalDepth
namespace Erdos1189.Global
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep Erdos1189.Adaptive
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open Transport Transport.Direct
variable {y : ℕ} {w : Index → FieldAt k} {F : Collection}

/-! Minimize an incompatibility by deletion, in decreasing numerical
order. At a sufficient depth every output is a genuine irreducible
system. At any depth a successful positive check has the same force. -/

def ask (k x r : ℕ) (P : Collection) (D : Mask) :=
  conflict k r P (D ∩ Sweep.stock k x)

instance (k x r : ℕ) (P : Collection) (D : Mask) : Decidable (ask k x r P D) := by
  unfold ask; infer_instance

def first (k x r : ℕ) (P : Collection) :=
  let U := Sweep.stock k x
  Scalar.trim (ask k x r P) (U.sort (· ≥ ·)) U

def valid (k x r : ℕ) (P : Collection) (S : Mask) :=
  S ⊆ Sweep.stock k x ∧ conflict k r P S

theorem asks (D : Mask) :
    ask k x r P D ↔ ∃ S ⊆ D, valid k x r P S := by
  constructor
  · intro j
    exact ⟨_,inter_subset_left,inter_subset_right,j⟩
  rintro ⟨S,h,s,c⟩
  exact larger (subset_inter h s) (fun _ m => proper k x _ (mem_inter.mp m).2) c

theorem greed (t : conflict k r P (Sweep.stock k x)) :
    let A := first k x r P
    valid k x r P A ∧
    ∀ B, valid k x r P B → ¬ B ⊂ A ∧ height A ≤ height B := by
  have q : ask k x r P (Sweep.stock k x) := by rwa [ask,inter_self]
  obtain ⟨_,a,g⟩ := Row.greedy (asks (k:=k) (x:=x) (r:=r) (P:=P)) q _
    (fun _ m => (mem_sort _).mpr m) (pairwise_sort _ (· ≥ ·))
  refine ⟨a,fun B m => ⟨?_,g.least ⟨m.1,m⟩⟩⟩
  intro u
  obtain ⟨i,p,b⟩ := exists_of_ssubset u
  obtain ⟨y,z,l,_⟩ := g B ⟨m.1,m⟩ i p b
  exact l (u.1 z)

theorem confirmed (t : conflict k r P (Sweep.stock k x))
    (p : opportunity k P (first k x r P)) :
    IsIrreducibleCoveringSet (first k x r P) ∧
    ∀ S ⊆ Sweep.stock k x, opportunity k P S → height (first k x r P) ≤ height S := by
  obtain ⟨a,g⟩ := greed t
  refine ⟨⟨p.2.2,?_⟩,fun S h z => (g S ⟨h,forces h Subset.rfl z _⟩).2⟩
  intro T q b
  have y : opportunity k P T :=
    ⟨(card_le_card q.1).trans p.1,fun Q m l => p.2.1 Q m (l.trans q.1),b⟩
  have d := q.1.trans a.1
  exact (g T ⟨d,forces d Subset.rfl y _⟩).1 q

theorem at_first (a : adequate k x r) (t : conflict k r P (Sweep.stock k x)) :
    opportunity k P (first k x r P) := by
  obtain ⟨m,h⟩ := greed t
  obtain ⟨S,q,p⟩ := (oracle a m.1).mp m.2
  have y := q.trans m.1
  have l : first k x r P ⊆ S := Classical.byContradiction
    fun u => (h S ⟨y,forces y Subset.rfl p _⟩).1 ⟨q,u⟩
  rwa [Subset.antisymm l q]

end Erdos1189.Global
