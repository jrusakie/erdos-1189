import Erdos1189.Climb

/-! No repeated query. An unsuccessful round discovers either a
genuine short generator or a maximal losing set in the specified pool.
These two families only enter the proof of the bound. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B U : Mask} {d k x p : ℕ} {P N F : Collection}

def short (k : ℕ) (F : Collection) := (basis F).filter fun C => C.card < k
def walls (k : ℕ) (U : Mask) :=
  (powersetCard k U).filter fun D => ¬Wins k D ∧
    ∀ B ∈ powersetCard k U, Leads D B → ¬Wins k B → B = D

theorem pool_good (h : U ⊆ Icc 2 x) (a : ℕ) (m : a ∈ U) : 1 < a :=
  (mem_Icc.mp (h m)).1

theorem short_ok (r : Represents k x F) (s : P ⊆ short k F) : Positive k P := by
  intro C m
  obtain ⟨b,t⟩ := mem_filter.mp (s m)
  exact ⟨(r.critical b).1,t⟩

theorem walls_ok (h : U ⊆ Icc 2 x) (s : N ⊆ walls k U) : Negative N := by
  intro D m
  obtain ⟨e,a,_⟩ := mem_filter.mp (s m)
  obtain ⟨g,b⟩ := mem_powersetCard.mp e
  exact ⟨fun _ ha => pool_good h _ (g ha),fun c => a (wins_iff.mpr ⟨c,b.le⟩)⟩

theorem discover_loss (h : U ⊆ Icc 2 x) (p : Positive k P)
    (test : probe k U P N = some A) (no : ¬Wins k A) : A ∈ walls k U ∧ A ∉ N := by
  obtain ⟨⟨a,r⟩,n⟩ := probe_ok (pool_good h) test
  refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨a.1,a.2.1⟩,no,?_⟩,
    fun m => n ⟨A,m,sub_leads Subset.rfl⟩⟩
  intro B mb g l
  obtain ⟨b,e⟩ := mem_powersetCard.mp mb
  apply r _ _ g
  refine ⟨b,e,?_⟩
  rintro ⟨C,c,z⟩
  exact l (wins_iff.mpr ⟨z.cover (p C c).1 (fun _ m => pool_good h _ (b m)),e.le⟩)

def promote (k x : ℕ) (A : Mask) := climb k x (slack x A) A

theorem discover_win (h : U ⊆ Icc 2 x) (r : Represents k x F)
    (test : probe k U P N = some A) (win : Wins k A) :
    promote k x A ∈ basis F ∧ promote k x A ∉ P ∧
      ((promote k x A).card = k ∨ promote k x A ∈ short k F) := by
  obtain ⟨⟨a,_⟩,_⟩ := probe_ok (pool_good h) test
  have w : Winner k x A := ⟨(wins_iff.mp win).1,a.2.1.le,fun d m =>
    (mem_Icc.mp (h (a.1 m))).2⟩
  obtain ⟨b,g⟩ := climb_ok r w (le_refl _)
  refine ⟨b,fun m => a.2.2 ⟨_,m,g⟩,?_⟩
  rcases (r.trim.1 _ b).2.1.eq_or_lt with e|l
  · exact Or.inl e
  · exact Or.inr (mem_filter.mpr ⟨b,l⟩)

def remaining (k : ℕ) (U : Mask) (F P N : Collection) :=
  (short k F \ P).card + (walls k U \ N).card

theorem reduce_card (a : A ∈ F) (b : A ∉ P) : (F \ insert A P).card < (F \ P).card := by
  apply card_lt_card
  refine ⟨fun E m => ?_,fun m => ?_⟩
  · obtain ⟨f,g⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨f,fun e => g (mem_insert_of_mem e)⟩
  · exact (mem_sdiff.mp (m (mem_sdiff.mpr ⟨a,b⟩))).2 (mem_insert_self _ _)

end Erdos1189.Transport
