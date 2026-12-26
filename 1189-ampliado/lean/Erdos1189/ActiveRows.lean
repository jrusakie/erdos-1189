import Erdos1189.SupportBlocks
/-! Pass from a whole row dependence to a nonzero component of maximal support. -/
namespace Erdos1189.Row
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {L k m i j n r d : ℕ} {u v : List ℕ} {S T U D : Finset ℕ}
    {b c e : Index} {ξ : K}

variable {l : Form K L}

def ZeroOn (L k r : ℕ) (u : List ℕ) (l : Form K L) :=
  ∀ b ∈ box k r u, l (parse K _ (balance L (vertices k b u))) = 0

def Highest (L k r : ℕ) (U : Finset ℕ) (l : Form K L) (e : Index) :=
  On U k r L e ∧ l (cell e []) ≠ 0 ∧
    ∀ c, On U k r L c → l (cell c []) ≠ 0 → c.support.card ≤ e.support.card

theorem origin (l : Form K L) (h : l (cell 0 []) ≠ 0) (U : Finset ℕ) (k r : ℕ) :
    ∃ e, Highest L k r U l e := by
  let V := (box k (r+1) (U.sort (· ≤ ·))).toFinset.filter fun b =>
    L ∣ load L b ∧ l (cell b []) ≠ 0
  have a (b : Index) : b ∈ V ↔ On U k r L b ∧ l (cell b []) ≠ 0 := by
    simp only [V,mem_filter,List.mem_toFinset,mem_box (sort_nodup _ _),
      sort_toFinset,mem_sort,On,and_assoc]
  have z : (0 : Index) ∈ V := (a _).mpr ⟨by simp [On,Valid,load_zero],h⟩
  obtain ⟨e,m,q⟩ := exists_max_image V (fun b => b.support.card) ⟨0,z⟩
  exact ⟨e,((a e).mp m).1,((a e).mp m).2,fun c v g => q c ((a c).mpr ⟨v,g⟩)⟩

theorem read_clip {P : Col} (l : Form K L)
    (w : ∀ c t, (c,t) ∈ P → l (cell c []) ≠ 0 → Valid S j c) :
    l (parse K _ (clip S j P)) = l (parse K _ P) := by
  induction P with
  | nil => simp [clip,parse]
  | cons p P ih =>
    rcases p with ⟨c,t⟩
    have e := ih (fun b y m => w b y (List.mem_cons_of_mem _ m))
    unfold clip at e ⊢
    rw [List.filter_cons,parse,map_add]
    split
    · rw [parse,map_add,e]
    next z =>
      have u : l (cell c []) = 0 := by
        by_contra v
        exact z (decide_eq_true (w c t List.mem_cons_self v))
      rw [e,map_smul,u,smul_zero,zero_add]

theorem in_cube (d : u.Nodup) (t : b ∈ box k r u) {a : ℚ}
    (m : (c,a) ∈ balance L (vertices k b u)) :
    On u.toFinset k r L c ∧ b.support ⊆ c.support := by
  obtain ⟨h,q⟩ := (mem_box d).mp t
  obtain ⟨_,y,w,e⟩ := (Phase.member d h).mp m
  exact ⟨⟨w,fun i g => (e i).2.trans (Nat.add_le_add_right (q i (List.mem_toFinset.mp g)) _),y⟩,
    Finsupp.support_mono (fun i => (e i).1)⟩

theorem highest_exact (d : u.Nodup) (f : v.Nodup)
    (w : ZeroOn L k r u l) (y : Highest L k r u.toFinset l e) (g : e.support = v.toFinset) :
    ExactRows L k r v l := by
  intro b t m
  have s : v.toFinset ⊆ u.toFinset := g ▸ y.1.1.1
  have p := box_down f s d le_rfl t
  rw [←clip_match K _ d f s le_rfl ((mem_box f).mp t).1]
  refine (read_clip l ?_).trans (w _ p)
  intro c a z n
  obtain ⟨q,h⟩ := in_cube d p z
  have c1 := y.2.2 c q n
  rw [g,←m] at c1
  exact ⟨(eq_of_subset_of_card_le h c1).symm.subset.trans m.subset,q.1.2⟩

theorem highest_wins (h : IsPrimitiveRoot ξ (period U)) (p : ∀ i ∈ U, 1 < i) (s : u.toFinset ⊆ U) (t : k ≤ m) (d : u.Nodup)
    {l : Form K (period U)} (w : ZeroOn (period U) k (m+1) u l)
    (y : Highest (period U) k (m+1) u.toFinset l e) : IsCoveringSet e.support := by
  let v := e.support.sort (· ≤ ·)
  have f : v.Nodup := sort_nodup _ _
  have g : e.support = v.toFinset := (sort_toFinset _ _).symm
  have a : On v.toFinset k (m+1) (period U) e := by
    refine ⟨⟨g.subset,y.1.1.2⟩,fun i h => y.1.2.1 i (y.1.1.1 (g.symm.subset h)),y.1.2.2⟩
  rw [g]
  exact must_win h p (g.symm.subset.trans (y.1.1.1.trans s)) t f (highest_exact d f w y g)
    a g y.2.1

theorem irred_pattern (p : ∀ i ∈ U, 1 < i) (s : S ⊆ U) (t : S.card ≤ k)
    (h : IsIrreducibleCoveringSet S) :
    ∃ e, On U k (k+1) (period U) e ∧ e.support = S := by
  let u := S.sort (· ≤ ·)
  have d : u.Nodup := sort_nodup _ _
  have l : u.toFinset = S := sort_toFinset _ _
  have v := l.subset.trans s
  have ζ := Complex.isPrimitiveRoot_exp (period U) (period_ne p)
  obtain ⟨a,w,n⟩ := full_relation ζ p v d (show IsCoveringSet u.toFinset by rw [l]; exact h.1)
    (show u.toFinset.card ≤ k by rwa [l]) (k+1)
  obtain ⟨e,g⟩ := origin a (n _ (by simp)) u.toFinset k (k+1)
  have y := highest_wins ζ p v le_rfl d w g
  have q : e.support ⊆ S := g.1.1.1.trans l.subset
  have eq : e.support = S :=
    Subset.antisymm q (by by_contra r; exact h.2 _ ⟨q,r⟩ y)
  refine ⟨e,⟨⟨q.trans s,g.1.1.2⟩,?_,g.1.2.2⟩,eq⟩
  intro i _
  by_cases z : i ∈ e.support
  · exact g.1.2.1 _ (g.1.1.1 z)
  rw [Finsupp.notMem_support_iff.mp z]
  exact Nat.zero_le _
end
end Erdos1189.Row
