import Erdos1189.WeakProjection
import Erdos1189.TileValue
import Mathlib.Data.Nat.Pairing
/-! Choices for a streaming feasibility implementation are individual
atoms. A node stores a current set of atoms and an allowed pool. -/
namespace Erdos1189.Grid.Stream
open Finset Fusion
abbrev Need := ℕ → Mask → Prop
variable {A B P Q L R : Demand} {a b : Atom} {c : Price} {k x n K E i m : ℕ}
    {W H U V S D : Mask} {j : Cut} {f : Need}

def stock (U : Mask) : Demand := U.biUnion fun d => (range d).image (fun b => (d,b))

theorem mem_stock : a ∈ stock U ↔ a.1 ∈ U ∧ a.2 < a.1 := by
  constructor
  · intro l
    obtain ⟨d,m,t⟩ := mem_biUnion.mp l
    obtain ⟨b,h,rfl⟩ := mem_image.mp t
    exact ⟨m,mem_range.mp h⟩
  · rintro ⟨m,e⟩
    exact mem_biUnion.mpr ⟨_,m,mem_image.mpr ⟨_,mem_range.mpr e,rfl⟩⟩

theorem good : P ⊆ stock U ↔ Good U P := ⟨fun s _ z => mem_stock.mp (s z),
  fun h _ m => mem_stock.mpr (h _ m)⟩

def due (c : Price) (P : Demand) := ∑ a ∈ P, c a.1 a.2

def ok (c : Price) (K E : ℕ) (P : Demand) :=
  Apart P ∧ P.card ≤ K ∧ due c P ≤ E
instance (c K E P) : Decidable (ok c K E P) := by
  unfold ok
  infer_instance

theorem ok.sub (v : ok c K E Q) (t : P ⊆ Q) : ok c K E P :=
  ⟨fun _ h _ z => v.1 _ (t h) _ (t z),(card_le_card t).trans v.2.1,
    (sum_le_sum_of_subset t).trans v.2.2⟩

theorem ok_nil (c : Price) (K E : ℕ) : ok c K E ∅ := by
  simp [ok,Apart,due]

def covers (z : ℕ) (a : Atom) := z % a.1 = a.2
instance (z a) : Decidable (covers z a) := Nat.decEq _ _

def missing (W : Mask) (P : Demand) :=
  W.filter fun z => ∀ a ∈ P, ¬ covers z a

theorem mem_missing : x ∈ missing W P ↔ x ∈ W ∧ ∀ a ∈ P, ¬ covers x a := mem_filter

def assemble (S : Mask) (r : Choice) : Demand := S.image fun d => (d,r d)

theorem assemble_card (S : Mask) (r : Choice) : (assemble S r).card = S.card :=
  card_image_of_injective S fun _ _ e => congrArg Prod.fst e

theorem assemble_price (S : Mask) (r : Choice) (c : Price) :
    due c (assemble S r) = bill c S r :=
  sum_image (fun _ _ _ _ e => congrArg Prod.fst e)

theorem assemble_ok {r : Choice} (t : S ⊆ U) (l : S.card ≤ K) (h : Regular S r)
    (e : bill c S r ≤ E) : assemble S r ⊆ stock U ∧ ok c K E (assemble S r) := by
  refine ⟨?_,?_,by rwa [assemble_card],by rwa [assemble_price]⟩
  · intro a m
    obtain ⟨d,z,rfl⟩ := mem_image.mp m
    exact mem_stock.mpr ⟨t z,h _ z⟩
  · intro a m b n i
    obtain ⟨d,_,rfl⟩ := mem_image.mp m
    obtain ⟨g,_,rfl⟩ := mem_image.mp n
    exact congrArg (fun y => (y,r y)) (show d = g from i)

theorem ok_reverse (p : P ⊆ stock U) (l : ok c K E P) :
    ∃ S ⊆ U, S.card ≤ K ∧ ∃ r, Regular S r ∧ bill c S r ≤ E ∧ assemble S r = P := by
  have v := good.mp p
  have f (i) (m : i ∈ labels P) : ∃ t, (i,t) ∈ P := by
    obtain ⟨a,n,rfl⟩ := mem_image.mp m
    exact ⟨a.2,n⟩
  choose! r m using f
  have a : assemble (labels P) r = P := by
    refine Subset.antisymm (image_subset_iff.mpr m) ?_
    intro b n
    have q : b.1 ∈ labels P := mem_image_of_mem _ n
    exact mem_image.mpr ⟨_,q,l.1 _ (m _ q) _ n rfl⟩
  exact ⟨_,label_subset v,labels_le.trans l.2.1,r,fun i t => (v _ (m i t)).2,
    by rw [←assemble_price,a]; exact l.2.2,a⟩

end Erdos1189.Grid.Stream
