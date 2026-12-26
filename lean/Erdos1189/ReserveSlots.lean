import Erdos1189.DigitBridge
/-! An improvement lemma for an assignment on already visited columns.
Any inclusion-maximal set of avoided rows still has the full Hall property
if the candidate rows did. The new letters need not respect previous choices. -/
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R : Finset I} {j : J} {s : ℕ}

def Slots (D : J → Finset ℕ) (S : I → Finset J) (E : Finset I) (T : Finset J) :=
  ∀ W ⊆ T, capacity D W ≤ (rows S E W).card

def Evade (D : J → Finset ℕ) (S : I → Finset J) (T : Finset J) (Y : Finset I)
    (a : I → J → ℕ) :=
  ∃ x : J → ℕ, (∀ j ∈ T, x j ∈ D j) ∧ ∀ i ∈ Y, ¬Reads S T x (a i) i

variable {E Y C : Finset I} {a : I → J → ℕ}

theorem first_hole (d : ¬Slots D S Y T) :
    ∃ H ⊆ T, (rows S Y H).card < capacity D H ∧
      ∀ V ⊂ H, capacity D V ≤ (rows S Y V).card := by
  let F := T.powerset.filter fun H => (rows S Y H).card < capacity D H
  unfold Slots at d
  push Not at d
  obtain ⟨H,s,h⟩ := d
  obtain ⟨V,u,g⟩ := exists_min_image F card
    (show F.Nonempty from ⟨_,mem_filter.mpr ⟨mem_powerset.mpr s,h⟩⟩)
  obtain ⟨q,b⟩ := mem_filter.mp u
  have t := mem_powerset.mp q
  refine ⟨V,t,b,fun W w => ?_⟩
  by_contra! e
  exact (card_lt_card w).not_ge (g W (mem_filter.mpr
    ⟨mem_powerset.mpr (w.1.trans t),e⟩))

theorem spare_position (u : (rows S Y T).card < capacity D T)
    (f : ∀ V ⊂ T, capacity D V ≤ (rows S Y V).card)
    {i : I} (b : ∃ j ∈ T, j ∈ S i) :
    Sparse D S (insert i (rows S Y T)) T := by
  intro W w
  have h : inside S (insert i (rows S Y T)) T W ⊆
      insert i (inside S (rows S Y T) T W) := by
    intro x m
    obtain ⟨g,e⟩ := member_inside.mp m
    exact mem_insert.mpr ((mem_insert.mp g).imp_right fun r => member_inside.mpr ⟨r,e⟩)
  rcases W.eq_empty_or_nonempty with rfl | n
  · have eq : inside S (insert i (rows S Y T)) T ∅ = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x m => ?_
      obtain ⟨g,e⟩ := member_inside.mp m
      have p : ∃ j ∈ T, j ∈ S x := (mem_insert.mp g).elim (fun k => k.symm ▸ b)
        fun z => (row_mem.mp z).2
      obtain ⟨j,l,r⟩ := p
      exact notMem_empty j (e _ l r)
    rw [eq,card_empty]
    exact Nat.zero_le _
  · have a := inside_rows S (rows S Y T) T W
    rw [rows_sub sdiff_subset] at a
    have c := cap_add D w
    have l := f (T \ W) ⟨sdiff_subset,by
      obtain ⟨j,m⟩ := n
      exact fun q => (mem_sdiff.mp (q (w m))).2 m⟩
    exact (card_le_card h).trans ((card_insert_le _ _).trans (by omega))


theorem improve (v : ∀ i, (D i).Nonempty) (s : Slots D S E T)
    (w : Evade D S T Y a) (d : ¬Slots D S Y T) :
    ∃ i ∈ E, i ∉ Y ∧ Evade D S T (insert i Y) a := by
  obtain ⟨H,t,h,f⟩ := first_hole d
  obtain ⟨i,m,e⟩ := exists_mem_notMem_of_card_lt_card (h.trans_le (s H t))
  obtain ⟨p,b⟩ := row_mem.mp m
  have n : i ∉ Y := fun g => e (row_mem.mpr ⟨g,b⟩)
  obtain ⟨x,g,c⟩ := w
  obtain ⟨z,l,u⟩ := escape (spare_position h f b) v a
  let y (j : J) := if j ∈ H then z j else x j
  refine ⟨i,p,n,y,fun j r => ?_,fun r k q => ?_⟩
  · unfold y
    split
    · exact l _
    · exact g _ r
  · by_cases T' : ∃ j ∈ H, j ∈ S r
    · apply u r (mem_insert.mpr ((mem_insert.mp k).imp_right fun r => row_mem.mpr ⟨r,T'⟩))
      intro j a1 a2
      simpa only [y,ite_eq_left a1] using q _ (t a1) a2
    · apply c r ((mem_insert.mp k).resolve_left fun e => T' (e.symm ▸ b))
      intro j a1 a2
      have m : j ∉ H := fun m => T' ⟨j,m,a2⟩
      simpa only [y,ite_eq_right m] using q j a1 a2

theorem reserve_slots (v : ∀ i, (D i).Nonempty) (s : Slots D S E T)
    (b : C ⊆ E) (w : Evade D S T C a) :
    ∃ Y ⊆ E, C ⊆ Y ∧ Slots D S Y T ∧ Evade D S T Y a := by
  let F := E.powerset.filter fun R => C ⊆ R ∧ Evade D S T R a
  obtain ⟨Y,m,c⟩ := exists_max_image F card
    (show F.Nonempty from ⟨_,mem_filter.mpr ⟨mem_powerset.mpr b,Subset.rfl,w⟩⟩)
  obtain ⟨r,b,u⟩ := mem_filter.mp m
  have l := mem_powerset.mp r
  refine ⟨Y,l,b,?_,u⟩
  by_contra d
  obtain ⟨i,g,n,e⟩ := improve v s u d
  have h := c (insert i Y) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset g l),b.trans (subset_insert _ _),e⟩)
  rw [card_insert_of_notMem n] at h
  omega

theorem slots_increase (s : Slots D S Y T) (b : Y ⊆ E) : Slots D S E T := by
  intro W w
  exact (s W w).trans (card_le_card fun _ h =>
    row_mem.mpr ⟨b (row_mem.mp h).1,(row_mem.mp h).2⟩)

theorem slots_adjoin (s : Slots D S Y T)
    (q : R.card = (D j).card - 1) (r : ∀ i ∈ R, j ∈ S i)
    (e : Disjoint Y R) : Slots D S (Y ∪ R) (insert j T) := by
  intro W w
  have l : W.erase j ⊆ T := fun _ h =>
    (mem_insert.mp (w (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
  by_cases f : j ∈ W
  · have g : rows S Y (W.erase j) ∪ R ⊆ rows S (Y ∪ R) W := by
      intro i b
      rcases mem_union.mp b with h | h
      · obtain ⟨u,t,a,x⟩ := row_mem.mp h
        exact row_mem.mpr ⟨mem_union_left _ u,t,(mem_erase.mp a).2,x⟩
      · exact row_mem.mpr ⟨mem_union_right _ h,j,f,r _ h⟩
    have d := card_le_card g
    rw [card_union_of_disjoint (e.mono_left (show rows S Y (W.erase j) ⊆ Y from filter_subset _ _)),q] at d
    have c : capacity D (W.erase j) + ((D j).card - 1) = capacity D W :=
      sum_erase_add _ _ f
    have := s _ l
    omega
  · rw [erase_eq_of_notMem f] at l
    exact slots_increase s subset_union_left _ l

end
end Erdos1189.Incidence
