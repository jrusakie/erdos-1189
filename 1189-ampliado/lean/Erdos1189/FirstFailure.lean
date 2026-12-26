import Erdos1189.MarkedPool
/-! An arbitrary downward-closed residual problem. The first failed
prefix supplies a compulsory hit. -/
namespace Erdos1189.Grid.Stream
open Finset Fusion
variable {A B P Q L R : Demand} {a b : Atom} {c : Price} {k x n K E i m : ℕ}
    {W H U V S D : Mask} {j : Cut} {f : Need}

variable [dec : ∀ i H, Decidable (f i H)]

def Down (f : Need) :=
  ∀ ⦃i m : ℕ⦄, i ≤ m → ∀ ⦃H W : Mask⦄, H ⊆ W → f m W → f i H

def untilAt (H : Mask) (x : ℕ) := H.filter (· ≤ x)

def faults (f : Need) [∀ i H, Decidable (f i H)] (m : ℕ) (H : Mask) :=
  H.filter fun z => ¬f m (untilAt H z)

def prefixSet (f : Need) [∀ i H, Decidable (f i H)] (m : ℕ) (H : Mask) :=
  if h : (faults f m H).Nonempty then untilAt H ((faults f m H).min' h) else H

theorem prefix_sub : prefixSet f m H ⊆ H := by
  unfold prefixSet
  split
  · exact filter_subset _ _
  · exact Subset.rfl

theorem prefix_fails (h : ¬f m H) : ¬f m (prefixSet f m H) := by
  unfold prefixSet
  split
  next v => exact (mem_filter.mp (min'_mem _ v)).2
  · exact h

def through (f : Need) [∀ i H, Decidable (f i H)] (W : Mask) (P : Demand) (a : Atom) :=
  ∃ z ∈ prefixSet f P.card (missing W P), covers z a
instance (W P a) : Decidable (through f W P a) := by
  unfold through
  infer_instance

theorem compulsory (p : Down f) (s : P ⊆ Q)
    (n : ¬f P.card (missing W P)) (t : f Q.card (missing W Q)) :
    ∃ a ∈ Q, a ∉ P ∧ through f W P a := by
  by_contra v
  apply prefix_fails n
  apply p (card_le_card s) _ t
  intro z l
  obtain ⟨x,u⟩ := mem_missing.mp (prefix_sub l)
  exact mem_missing.mpr ⟨x,fun a m y => v ⟨a,m,fun r => u a r y,z,l,y⟩⟩

def rank (a : Atom) := Nat.pair a.1 a.2

theorem rank_inj : Function.Injective rank :=
  fun _ _ e => Prod.ext (Nat.pair_eq_pair.mp e).1 (Nat.pair_eq_pair.mp e).2

def moves (f : Need) [∀ i H, Decidable (f i H)] (W : Mask) (c : Price) (K E : ℕ)
    (P L : Demand) :=
  (L \ P).filter fun a => through f W P a ∧ ok c K E (insert a P)

def shrink (L R : Demand) (a : Atom) :=
  L.filter fun b => b ∈ R → rank a ≤ rank b

theorem mem_moves : a ∈ moves f W c K E P L ↔
    (a ∈ L ∧ a ∉ P) ∧ through f W P a ∧ ok c K E (insert a P) := by
  simp only [moves,mem_filter,mem_sdiff]

theorem reduce_pool (l : P ⊆ L) (t : a ∈ moves f W c K E P L) :
    insert a P ⊆ shrink L (moves f W c K E P L) a := by
  refine insert_subset (mem_filter.mpr ⟨(mem_moves.mp t).1.1,fun _ => le_rfl⟩) ?_
  exact fun _ m => mem_filter.mpr ⟨l m,fun r => ((mem_moves.mp r).1.2 m).elim⟩

theorem advance (p : Down f) (s : P ⊆ Q) (g : Q ⊆ L) (o : ok c K E Q)
    (n : ¬f P.card (missing W P)) (t : f Q.card (missing W Q)) :
    ∃ a ∈ moves f W c K E P L, insert a P ⊆ Q ∧ Q ⊆ shrink L (moves f W c K E P L) a := by
  obtain ⟨b,h,e,u⟩ := compulsory p s n t
  let R := moves f W c K E P L
  have v : (R ∩ Q).Nonempty := ⟨b,mem_inter.mpr
    ⟨mem_moves.mpr ⟨⟨g h,e⟩,u,o.sub (insert_subset h s)⟩,h⟩⟩
  obtain ⟨a,i,j⟩ := exists_min_image _ rank v
  obtain ⟨r,l⟩ := mem_inter.mp i
  exact ⟨a,r,insert_subset l s,fun _ m => mem_filter.mpr
    ⟨g m,fun w => j _ (mem_inter.mpr ⟨w,m⟩)⟩⟩

end Erdos1189.Grid.Stream
