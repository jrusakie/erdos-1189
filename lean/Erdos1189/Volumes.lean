import Erdos1189.Dimensions

namespace Erdos1189.Supply
open Finset Box Box.Group
open scoped Classical
noncomputable section

variable {V W : Type}

theorem left_volume [DecidableEq V] [DecidableEq W] (q : V → ℕ) (p : W → ℕ) (A : Finset V) :
    volume (Sum.elim q p) (A.image Sum.inl) = volume q A := by
  rw [volume,prod_image Sum.inl_injective.injOn]
  rfl

theorem right_volume [DecidableEq V] [DecidableEq W] (q : V → ℕ) (p : W → ℕ) (B : Finset W) :
    volume (Sum.elim q p) (B.image Sum.inr) = volume p B := by
  rw [volume,prod_image Sum.inr_injective.injOn]
  rfl

theorem both_volume (q : V → ℕ) (p : W → ℕ) (A : Finset V) (B : Finset W) :
    volume (Sum.elim q p) (A.image Sum.inl ∪ B.image Sum.inr) = volume q A * volume p B := by
  have sep : Disjoint (A.image (Sum.inl : V → V ⊕ W)) (B.image Sum.inr) := by
    refine disjoint_left.mpr ?_
    intro z hz h
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    simp at h
  rw [volume,prod_union sep,prod_image Sum.inl_injective.injOn,prod_image Sum.inr_injective.injOn]
  rfl

theorem graft_left_vol {R T : Type} (P : Plan V R) (Q : Plan W T) (r₀ r : R) :
    volume (graft P Q r₀).size ((graft P Q r₀).scope (.inl r)) = volume P.size (P.scope r) := by
  simp only [graft, Sum.elim_inl,volume]
  rw [prod_image Sum.inl_injective.injOn]
  rfl

theorem graft_right_vol {R T : Type} (P : Plan V R) (Q : Plan W T) (r₀ : R) (t : T) :
    volume (graft P Q r₀).size ((graft P Q r₀).scope (.inr t)) =
      volume P.size (P.scope r₀) * volume Q.size (Q.scope t) := both_volume P.size Q.size _ _

variable {n : ℕ} {J I K L : Type}
  [Fintype J] [Fintype I] [Fintype K] [Fintype L]
  [DecidableEq J] [DecidableEq I] [DecidableEq K] [DecidableEq L]
  {g : Group J I} {h : Group K L}

def UnitCost {R : Type} (P : Plan V R) (n : ℕ) (r : R) :=
  P.quota r ≤ n^75 ∧ P.quota r * volume P.size (P.scope r) ≤ n^200

theorem selector_cost (a : Sized g n) (hn : Rich n) (r : Family J I) :
    UnitCost g.plan n r := by
  have sm : g.plan.quota r ≤ n^75 := by
    rcases r with (_| (j| (j|i)))
    · exact (Nat.sub_le ..).trans (a.head.2.trans (hn.pow (by decide)))
    · exact (Nat.sub_le ..).trans ((a.branch j).2.trans (hn.pow (by decide)))
    · exact pow_pos hn.positive _
    · exact (Nat.sub_le ..).trans (a.payload i).2
  refine ⟨sm,hn.mul sm (show volume g.plan.size (g.plan.scope r) ≤ n^116 from ?_) (by decide)⟩
  rcases r with (_| (j| (j|i))) <;> simp [volume,plan,child,leaf,level]
  · exact a.head.2.trans (hn.pow (by decide))
  · exact (a.branch j).2.trans (hn.pow (by decide))
  · exact hn.mul a.head.2 (a.branch j).2 (by decide)
  · exact hn.mul (a.branch i.1).2 (a.payload i).2 (by decide)

theorem product_cost (a : Sized g n) (b : Sized h n) (hn : Rich n) (r : Rows J I K L) :
    UnitCost (g.product h) n r := by
  rcases r with (r| (s| ⟨i,j⟩))
  · simp only [UnitCost,product,Sum.elim_inl,left_volume]
    exact (selector_cost a hn r)
  · simp only [UnitCost,product,Sum.elim_inr,Sum.elim_inl,right_volume]
    exact (selector_cost b hn s)
  · refine ⟨hn.mul (a.bound hn i) (b.bound hn j) (by decide),?_⟩
    simp [volume,product,leaf,level]
    rw [mul_mul_mul_comm]
    exact hn.mul (a.rooms i) (b.rooms j) (by decide)

theorem adjusted_cost {p q δ : ℕ} (a : Sized g n) (b : Sized h n) (hn : Rich n)
    (hp : p ≤ n^52) (hq : q ≤ n^52) (hd : δ < q) (r : Roles J I K L) :
    UnitCost (g.adjusted h p q δ) n r := by
  let P := g.product h
  let Q := rect p q (δ+1)
  rcases r with r|t
  · have hc := product_cost a b hn r
    have le : (g.adjusted h p q δ).quota (.inl r) ≤ P.quota r := Nat.sub_le .. 
    refine ⟨le.trans hc.1,?_⟩
    rw [adjusted,graft_left_vol]
    exact (Nat.mul_le_mul_right _ le).trans hc.2
  have cap : Q.quota t ≤ n^53 := by
    have := hn.large
    have hh := hn.absorb (by omega : 2 ≤ n) (by decide : 52 < 53)
    rcases t with (_|(_|_)) <;> simp only [Q,rect] <;> omega
  have vw : volume Q.size (Q.scope t) ≤ n^104 := by
    rcases t with (_|(_|_)) <;> simp [Q,volume,rect]
    · exact hn.mul hp hq (by decide)
    · exact hq.trans (hn.pow (by decide))
    · exact hp.trans (hn.pow (by decide))
  have va : volume P.size (P.scope (.inl none)) ≤ n^41 := by
    simpa [P,product,plan,volume,level] using a.head.2
  refine ⟨cap.trans (hn.pow (by decide)),?_⟩
  rw [adjusted,graft_right_vol]
  exact hn.mul cap (hn.mul (k:=145) va vw (by decide)) (by decide)

theorem reads_all [Nonempty J] [Nonempty I] {p q δ : ℕ}
    (a : Sized g n) (hn : Rich n) (h : Group K L) :
    ∃ r, n^39 ≤ (g.adjusted h p q δ).quota r := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (J × I))
  refine ⟨.inl (.inl (ban i)),?_⟩
  have := a.bound hn i
  have := (a.payload i).1
  have := hn.pow (by decide : 39 ≤ 70)
  have := hn.pow (by decide : 30 ≤ 39)
  have := hn.large
  have := hn.absorb (by omega : 2 ≤ n) (by decide : 39 < 70)
  simp [adjusted,graft,product,plan,ban]
  omega

end
end Erdos1189.Supply
