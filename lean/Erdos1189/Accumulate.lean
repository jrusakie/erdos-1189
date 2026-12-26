import Erdos1189.Hunt

/-! Learn the *whole* canonical generating set from one scalar witness
per successful round. No input list of winning or irreducible supports. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C D G : Mask} {k x n j : ℕ} {P F : Collection}

def respond (k x : ℕ) (P : Collection) : Collection :=
  (maxima (pool x) P).filter fun D => (batch k D).Nonempty

def discover (k x : ℕ) (P : Collection) (e : (respond k x P).Nonempty) :=
  takePeak k x (readOne (respond k x P) e) (mem_filter.mp (readOne_info e).1).2

theorem discover_ok (r : Represents k x F) (e : (respond k x P).Nonempty) :
    discover k x P e ∈ basis F ∧ discover k x P e ∉ P := by
  let D := readOne (respond k x P) e
  obtain ⟨m,b⟩ := mem_filter.mp (show D ∈ respond k x P from (readOne_info e).1)
  obtain ⟨s,o,_⟩ := mem_maxima.mp m
  have u : pool x ⊆ Icc 2 x := filter_subset _ _
  obtain ⟨t,c,w⟩ := batch_mem (pool_good (s.trans u)) (readOne_info b).1
  have a : Winner k x (readOne (batch k D) b) :=
    ⟨w,c,fun _ l => (mem_Icc.mp (u (s (t l)))).2⟩
  have h : discover k x P e ∈ basis F ∧
      Leads (discover k x P e) (readOne (batch k D) b) :=
    climb_ok r a (le_refl _)
  exact ⟨h.1,fun v => o ⟨_,v,h.2.trans (sub_leads t)⟩⟩

theorem missing (r : Represents k x F) (s : P ⊆ basis F) (m : G ∈ basis F)
    (n : G ∉ P) : (respond k x P).Nonempty := by
  have w := r.trim.1 G m
  have v := pool_mem (r.critical m) w.2.2
  have openG : ¬ blockedBy P G := by
    rintro ⟨C,c,h⟩
    exact n (((r.mem_iff.mp m).2 C (r.trim.1 C (s c)) h) ▸ c)
  have o := pool_good (filter_subset _ _ : pool x ⊆ Icc 2 x)
  obtain ⟨D,d,t⟩ := extend_free o v openG
  have good : ∀ a ∈ D, 1 < a := fun a l => o a ((mem_maxima.mp d).1 l)
  obtain ⟨B,b,e,c⟩ := t.transfer w.1 good
  refine ⟨D,mem_filter.mpr ⟨d,?_⟩⟩
  exact Classical.byContradiction fun z => (batch_empty good).mp z B b (e.le.trans w.2.1) c

def collectAll (k x : ℕ) : ℕ → Collection → Collection × ℕ
  | 0,P => (P,0)
  | n+1,P =>
    if h : (respond k x P).Nonempty then
      let z := collectAll k x n (insert (discover k x P h) P)
      (z.1,z.2+1)
    else (P,1)

theorem collectAll_ok (r : Represents k x F) (s : P ⊆ basis F)
    (h : (basis F \ P).card < n) :
    collectAll k x n P = (basis F,(basis F \ P).card+1) := by
  induction n generalizing P with
  | zero => omega
  | succ n ih =>
    rw [collectAll]
    split
    · rename_i e
      obtain ⟨m,a⟩ := discover_ok r e
      have u : basis F \ insert (discover k x P e) P =
          (basis F \ P).erase (discover k x P e) := by
        ext t; simp; tauto
      have j := card_erase_add_one (mem_sdiff.mpr ⟨m,a⟩)
      rw [←u] at j
      rw [ih (insert_subset m s) (by omega)]
      simp only [j]
    · rename_i e
      have t : basis F ⊆ P := fun _ m =>
        Classical.byContradiction fun l => e (missing r s m l)
      rw [Subset.antisymm t s,sdiff_self]
      rfl

def generators (k x : ℕ) := collectAll k x (2^x+1) ∅

theorem generators_ok (r : Represents k x F) :
    generators k x = (basis F,(basis F).card+1) := by
  have sub : basis F ⊆ (Icc 2 x).powerset := by
    intro A a
    obtain ⟨w,_,v⟩ := r.trim.1 _ a
    exact mem_powerset.mpr (fun d hd => mem_Icc.mpr ⟨w.1 _ hd,v _ hd⟩)
  have size := card_le_card sub
  rw [card_powerset,Nat.card_Icc] at size
  have cap : (basis F \ ∅).card < 2^x+1 := by
    rw [sdiff_empty]
    exact Nat.lt_succ_of_le (size.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  simpa only [generators,sdiff_empty] using collectAll_ok r (empty_subset _) cap

/-- Existence only. The algorithm takes no such family as input. -/
theorem finite_rep (k x : ℕ) : ∃ F, Represents k x F := by
  classical
  refine ⟨(Icc 2 x).powerset.filter (Winner k x),fun _ h => (mem_filter.mp h).2,
    fun A w => ⟨A,mem_filter.mpr ⟨mem_powerset.mpr ?_,w⟩,sub_leads Subset.rfl⟩⟩
  exact fun d m => mem_Icc.mpr ⟨w.1.1 d m,w.2.2 d m⟩

theorem generator_rep (k x : ℕ) : Represents k x (generators k x).1 := by
  obtain ⟨F,r⟩ := finite_rep k x
  rw [generators_ok r]
  exact r.trim

end Erdos1189.Transport
