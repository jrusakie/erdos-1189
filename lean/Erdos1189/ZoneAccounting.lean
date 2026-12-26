import Erdos1189.RawCost
/-! An exterior call is charged only for one local problem at a time.
Exterior and local marks have disjoint pools and recover their origins. -/
namespace Erdos1189.Grid.Stream
open Finset Fusion
variable {A B P Q L R : Demand} {a b : Atom} {c : Price} {k x n K E i m : ℕ}
    {W H U V S D : Mask} {j : Cut} {f : Need}

theorem in_rows :
    P ∈ cone zero K 0 ∅ (stock U) ↔ P ⊆ stock U ∧ Apart P ∧ P.card ≤ K := by
  simp [mem_cone,ok,due,zero]

theorem zone_merge (p : P ∈ cone zero K 0 ∅ (stock (outside U j)))
    (q : Q ∈ cone zero (K - P.card) 0 ∅ (stock (inside U j))) :
    P ∪ Q ∈ cone zero K 0 ∅ (stock U) := by
  obtain ⟨s,r,e⟩ := in_rows.mp p
  obtain ⟨t,l,v⟩ := in_rows.mp q
  have left (a) (m : a ∈ P) := mem_filter.mp (mem_stock.mp (s m)).1
  have right (a) (m : a ∈ Q) := mem_filter.mp (mem_stock.mp (t m)).1
  refine in_rows.mpr ⟨?_,?_,(card_union_le _ _).trans (by omega)⟩
  · intro a m
    rcases mem_union.mp m with y|y
    · exact mem_stock.mpr ⟨(left _ y).1,(mem_stock.mp (s y)).2⟩
    · exact mem_stock.mpr ⟨(right _ y).1,(mem_stock.mp (t y)).2⟩
  · intro a m b n h
    rcases mem_union.mp m with i|i <;> rcases mem_union.mp n with w|w
    · exact r _ i _ w h
    · exact ((left _ i).2 (h.symm ▸ (right _ w).2)).elim
    · exact ((left _ w).2 (h ▸ (right _ i).2)).elim
    · exact l _ i _ w h

theorem zone_recover (p : P ∈ cone zero K 0 ∅ (stock (outside U j)))
    (q : Q ∈ cone zero (K - P.card) 0 ∅ (stock (inside U j))) :
    (P ∪ Q).filter (fun a => ¬ j.1 ∣ a.1) = P ∧
    (P ∪ Q).filter (fun a => j.1 ∣ a.1) = Q := by
  have left (a) (m : a ∈ P) := (mem_filter.mp (mem_stock.mp ((in_rows.mp p).1 m)).1).2
  have right (a) (m : a ∈ Q) := (mem_filter.mp (mem_stock.mp ((in_rows.mp q).1 m)).1).2
  constructor
  · ext a
    simp only [mem_filter,mem_union]
    exact ⟨fun ⟨u,n⟩ => u.resolve_right (fun v => n (right _ v)),
      fun m => ⟨.inl m,left _ m⟩⟩
  · ext a
    simp only [mem_filter,mem_union]
    exact ⟨fun ⟨u,n⟩ => u.resolve_left (fun v => left _ v n),
      fun m => ⟨.inr m,right _ m⟩⟩

theorem combined (K : ℕ) (U : Mask) (j : Cut) :
    ∑ P ∈ cone zero K 0 ∅ (stock (outside U j)), count zero (K - P.card) 0 (inside U j) ≤
      count zero K 0 U := by
  let F (P : Demand) := cone zero (K-P.card) 0 ∅ (stock (inside U j))
  change ∑ P ∈ cone zero K 0 ∅ (stock (outside U j)), (F P).card ≤ _
  rw [← card_sigma]
  let g (t : Sigma fun _ : Demand => Demand) := t.1 ∪ t.2
  apply card_le_card_of_injOn g
  · intro t h
    obtain ⟨y,z⟩ := mem_sigma.mp h
    exact zone_merge y z
  · rintro ⟨P,Q⟩ a ⟨R,B⟩ b e
    obtain ⟨p,q⟩ := mem_sigma.mp a
    obtain ⟨r,l⟩ := mem_sigma.mp b
    change P ∪ Q = R ∪ B at e
    have d := zone_recover p q
    change (P ∪ Q).filter (fun a => ¬ j.1 ∣ a.1) = P ∧
      (P ∪ Q).filter (fun a => j.1 ∣ a.1) = Q at d
    rw [e] at d
    have h := zone_recover r l
    have v : P = R := d.1.symm.trans h.1
    have w : Q = B := d.2.symm.trans h.2
    rw [v,w]

theorem outside_charge (W U : Mask) (K k : ℕ) (j : Cut) :
    fee (fun P => count zero (K - P.card) 0 (inside U j)) (joinTest U k K j)
      W zero K 0 (K+1) ∅ (stock (outside U j)) ≤ count zero K 0 U :=
  (fee_le _ (empty_subset _) (ok_nil _ _ _)).trans (combined K U j)

theorem local_charge {V : Mask} (s : V ⊆ inside U j) (p : i ≤ K - P.card) :
    fee (fun _ => 1) emptyOnly H zero i 0 (i+1) ∅ (stock V) ≤
      count zero (K-P.card) 0 (inside U j) := by
  refine attempts.trans (card_le_card ?_)
  intro Q t
  obtain ⟨m,l,e⟩ := in_rows.mp t
  exact in_rows.mpr ⟨good.mpr (fun _ h =>
    ⟨s (good.mp m _ h).1,(good.mp m _ h).2⟩),l,e.trans p⟩

end Erdos1189.Grid.Stream
