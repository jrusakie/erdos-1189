import Erdos1189.TapeCheck
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}
open Erdos1189.Register

/-! Realize the three functions by finite machines. The realization is
not required to be sparse, and need not be used by a verifier. -/

variable (u : List ℕ) (r : ℕ)

def plainTable (w : Quote k) : Plain k :=
  table (opts (power r) u) (fun t => ⇑t) w

def longTable (R : QuotientTable k) : Decorated k :=
  table (opts (power r) u ×ˢ opts token u ×ˢ opts digit u)
    (fun t => letters t.1 t.2.1 t.2.2) (fun t => R t.1 t.2.1 t.2.2)

variable {u r}

theorem plain_value (d : u.Nodup) (w : Quote k) (s : e ∈ opts (power r) u) :
    quotation u (plainTable u r w) e = w e := by
  rw [quotation,plainTable]
  refine table_score (opts (power r) u) (fun t : Index => ⇑t) w u e s ?_
  exact fun _ t h => ext_index ((opts_iff d).mp s).1 ((opts_iff d).mp t).1 h

theorem long_value (d : u.Nodup) (R : QuotientTable k) (s : e ∈ opts (power r) u)
    (a : c ∈ opts token u) (t : z ∈ opts digit u) :
    quotient u (longTable u r R) e c z = R e c z := by
  have v : (e,c,z) ∈ opts (power r) u ×ˢ opts token u ×ˢ opts digit u :=
    mem_product.mpr ⟨s,mem_product.mpr ⟨a,t⟩⟩
  rw [quotient,longTable]
  apply table_score (opts (power r) u ×ˢ opts token u ×ˢ opts digit u)
    (fun t => letters t.1 t.2.1 t.2.2)
    (fun t => R t.1 t.2.1 t.2.2) u (e,c,z) v
  rintro ⟨e',c',z'⟩ w h
  obtain ⟨s',y⟩ := mem_product.mp w
  obtain ⟨a',t'⟩ := mem_product.mp y
  exact Prod.ext (ext_index ((opts_iff d).mp s).1 ((opts_iff d).mp s').1
    (fun i m => congrArg Prod.fst (h i m))) (Prod.ext
      (ext_index ((opts_iff d).mp a).1 ((opts_iff d).mp a').1
        (fun i m => congrArg (fun y : Letter => y.2.1) (h i m)))
      (ext_index ((opts_iff d).mp t).1 ((opts_iff d).mp t').1
        (fun i m => congrArg (fun y : Letter => y.2.2) (h i m))))

theorem fits (d : u.Nodup) (s : e ∈ opts (power r) u) (m : b ∈ neighbors r e) :
    b ∈ opts (power r) u := by
  have h := mem_neighbors.mp m
  rw [power_iff d]
  refine ⟨fun i a => ((power_iff d).mp s).1 (Finsupp.mem_support_iff.mpr ?_),?_⟩
  · have := Finsupp.mem_support_iff.mp a
    have := h i
    omega
  exact fun i _ => (h i).1.trans (Nat.le_succ _)

theorem due_table (d : u.Nodup) (s : e ∈ opts (power r) u) (w : Quote k) :
    amountDue r (quotation u (plainTable u r w)) e = amountDue r w e := by
  unfold amountDue
  congr 1
  exact List.map_congr_left (fun _ m => plain_value d w (fits d s m))

theorem contribution_table (d : u.Nodup) (s : e ∈ opts (power r) u)
    (a : c ∈ opts token u) (t : z ∈ opts digit u) (R : QuotientTable k) (B : Mask → Prop) :
    contribution u B (quotient u (longTable u r R)) e c z = contribution u B R e c z := by
  rw [contribution,contribution,long_value d R s a t]

theorem response_table (d : u.Nodup) (s : e ∈ opts (power r) u)
    (v : ∀ i ∈ u, 1 < i) (R : QuotientTable k) (B : Mask → Prop) :
    response u B (quotient u (longTable u r R)) e = response u B R e :=
  sum_congr rfl fun _ m => contribution_table d s m (at_zero u d v) R B

end
end Erdos1189.Tape
