import Erdos1189.Spectrum

/-! The contribution of a single component is a maximum of
order statistics. It uses no covering predicate or mark assignments. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C D G : Mask} {k x n j t : ℕ} {P F : Collection}

def cutsAt (D : Mask) (n : ℕ) := (insert 0 D).filter fun d => n ≤ (upto D d).card
def item (D : Mask) (n : ℕ) :=
  if h : (cutsAt D n).Nonempty then (cutsAt D n).min' h else 0

theorem upto_mono (e : n ≤ t) : upto D n ⊆ upto D t :=
  fun _ m => mem_upto.mpr ⟨(mem_upto.mp m).1,(mem_upto.mp m).2.trans e⟩

theorem cut_at (c : n ≤ (upto D t).card) : ∃ d ∈ cutsAt D n, d ≤ t := by
  let d := (upto D t).sup id
  have v : d ∈ insert 0 D := by
    by_cases h : (upto D t).Nonempty
    · obtain ⟨u,m,f⟩ := exists_max_image (upto D t) id h
      have g : d = u := (Finset.sup_le f).antisymm (Finset.le_sup (f:=id) m)
      rw [g]
      exact mem_insert_of_mem (mem_upto.mp m).1
    have g : d = 0 := by simp [d,not_nonempty_iff_eq_empty.mp h]
    rw [g]; exact mem_insert_self _ _
  have s : upto D t ⊆ upto D d :=
    fun _ m => mem_upto.mpr ⟨(mem_upto.mp m).1,Finset.le_sup (f:=id) m⟩
  exact ⟨d,mem_filter.mpr ⟨v,c.trans (card_le_card s)⟩,
    Finset.sup_le fun _ m => (mem_upto.mp m).2⟩

theorem item_le (e : n ≤ D.card) : item D n ≤ t ↔ n ≤ (upto D t).card := by
  have s : D ⊆ upto D (D.sup id) :=
    fun _ m => mem_upto.mpr ⟨m,Finset.le_sup (f:=id) m⟩
  obtain ⟨d,m,_⟩ := cut_at (e.trans (card_le_card s))
  have a : (cutsAt D n).Nonempty := ⟨d,m⟩
  rw [item,dite_eq_left a]
  constructor
  · intro l
    exact (mem_filter.mp (min'_mem _ a)).2.trans (card_le_card (upto_mono l))
  · intro c
    obtain ⟨v,h,f⟩ := cut_at c
    exact (min'_le _ v h).trans f

def bottleneck (G D : Mask) :=
  G.powerset.sup fun T => item (lower T D) T.card

theorem lower_upto (C D : Mask) (t : ℕ) :
    lower C (upto D t) = upto (lower C D) t := by
  ext d
  simp only [mem_lower,mem_upto]
  tauto

theorem bottleneck_le (h : Leads G D) :
    bottleneck G D ≤ t ↔ Leads G (upto D t) := by
  unfold bottleneck Leads
  rw [Finset.sup_le_iff]
  exact forall_congr' fun T => forall_congr' fun m =>
    by rw [item_le (h T m),lower_upto]

theorem terminal_description (h : Leads G D) :
    terminal G D = (lower G D).filter fun d => bottleneck G D ≤ d := by
  ext d
  simp only [terminal,mem_filter,bottleneck_le h]

theorem first_terminal (h : Leads G D) (p : G.Nonempty) :
    IsLeast (terminal G D : Set ℕ) (bottleneck G D) := by
  have e := (bottleneck_le h).mp (le_refl _)
  obtain ⟨B,b⟩ := e.image_exists
  have ne : B.Nonempty := card_pos.mp (b.2.1.symm ▸ card_pos.mpr p)
  have a : ImageOf G D B := ⟨b.1.trans (filter_subset _ _),b.2⟩
  have z := terminal_iff.mpr ⟨B,a,isGreatest_max' B ne⟩
  have low : ∀ t ∈ terminal G D, bottleneck G D ≤ t :=
    fun _ t => (bottleneck_le h).mpr (mem_filter.mp t).2
  have eq := (low _ z).antisymm ((mem_upto.mp (b.1 (max'_mem _ ne))).2)
  exact ⟨eq.symm ▸ z,fun _ m => low _ m⟩

end Erdos1189.Transport
