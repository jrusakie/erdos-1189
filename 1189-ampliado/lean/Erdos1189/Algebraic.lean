import Erdos1189.WeakProjection

/-! Arithmetic endpoint without an array of period points or a scan
over the original residue choices. The cutoff is the very same one as
in Transport.solve. -/
namespace Erdos1189.Fusion
open Finset Grid Transport
variable {U S : Mask} {j k x : ℕ}

def seeds (U : Mask) (k : ℕ) : Collection :=
  (range (k+1)).biUnion fun j => (whole U j).image labels

theorem seeds_cover (v : ∀ i ∈ U, 1 < i) (cl : ClosedBelow U)
    (m : S ∈ seeds U k) : S ⊆ U ∧ S.card ≤ k ∧ IsCoveringSet S := by
  obtain ⟨j,h,n⟩ := mem_biUnion.mp m
  obtain ⟨A,t,rfl⟩ := mem_image.mp n
  obtain ⟨⟨g,b,p⟩,s⟩ := (whole_ok v cl j).1 A t
  exact ⟨label_subset g,labels_le.trans (b.trans (Nat.le_of_lt_succ (mem_range.mp h))),
    covered v g p s⟩

theorem seeds_lift (v : ∀ i ∈ U, 1 < i) (cl : ClosedBelow U) (s : S ⊆ U)
    (ir : IsIrreducibleCoveringSet S) (l : S.card ≤ k) :
    ∃ A ∈ seeds U k, Leads A S := by
  obtain ⟨B,h,p,z⟩ := marked v s ir.1
  obtain ⟨A,m,u⟩ := (whole_ok v cl S.card).2 _ h p
  have t := (whole_ok v cl S.card).1 A m
  refine ⟨labels A,mem_biUnion.mpr
    ⟨_,mem_range.mpr (Nat.lt_succ_of_le l),mem_image_of_mem _ m⟩,?_⟩
  have v := salvage v h u t.2 (z.symm ▸ ir) (t.1.2.1.trans (congrArg card z.symm).le)
  exact z ▸ v

def generators (k x : ℕ) := seeds (pool x) k

theorem represents (k x : ℕ) : Represents k x (generators k x) := by
  have v : ∀ a ∈ pool x, 1 < a := fun _ h => (mem_Icc.mp (mem_filter.mp h).1).1
  constructor
  · intro A m
    obtain ⟨s,c,w⟩ := seeds_cover v (pool_closed _) m
    exact ⟨w,c,fun _ n => (mem_Icc.mp (mem_filter.mp (s n)).1).2⟩
  · rintro A ⟨w,c,l⟩
    obtain ⟨B,s,r⟩ := reduce_to_irreducible w
    have e := pool_mem r (fun _ m => l _ (s m))
    obtain ⟨C,m,g⟩ := seeds_lift v (pool_closed _) e r ((card_le_card s).trans c)
    exact ⟨C,m,g.trans (sub_leads s)⟩

theorem same_basis (k x : ℕ) : basis (generators k x) = basis (top k x) :=
  (represents k x).canonical (at_top k x)

theorem exact_at (k x : ℕ) :
    IsLeast (largestModulus k) x ↔
      (tips k (generators k x)).Nonempty ∧ Locked k x (generators k x) :=
  endpoint (represents k x)

theorem present (k x : ℕ) :
    ¬Blocked k (generators k x) ↔ ∃ z ∈ largestModulus k, z ≤ x := by
  rw [stop_iff,not_not]
  exact (represents k x).present

end Erdos1189.Fusion
