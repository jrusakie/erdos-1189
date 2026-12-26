import Erdos1189.PartialMatch
/-! Classify label sets by their first greedy independent subset.
A whole class is one inclusion interval, with explicit endpoints. -/
namespace Erdos1189.Transport.Tiling
open Finset Grid Direct
variable {A B C D G M R U T S H V Y J K : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

def initial (B : Mask) (d : ℕ) := B.filter (· < d)

def Reach (G B : Mask) (d : ℕ) := d ∈ B ∨ ¬Fits G (insert d (initial B d))
instance (G B : Mask) (d : ℕ) : Decidable (Reach G B d) := by
  unfold Reach
  infer_instance

def ceiling (G D B : Mask) := D.filter (Reach G B)

def Trace (G A B : Mask) := Fits G B ∧ B ⊆ A ∧ ∀ d ∈ A, Reach G B d

theorem Trace.test (p : Trace G A B) (d : ℕ) :
    d ∈ B ↔ d ∈ A ∧ Fits G (insert d (initial B d)) := by
  refine ⟨fun h => ⟨p.2.1 h,p.1.sub (insert_subset h (filter_subset _ _))⟩,fun h => ?_⟩
  exact (p.2.2 d h.1).resolve_right (not_not.mpr h.2)

theorem Trace.unique (p : Trace G A B) (q : Trace G A C) : B = C := by
  ext d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have e : initial B d = initial C d := by
      ext i
      simp only [initial,mem_filter]
      exact ⟨fun ⟨b,t⟩ => ⟨(ih i t).mp b,t⟩,fun ⟨c,t⟩ => ⟨(ih i t).mpr c,t⟩⟩
    rw [p.test,q.test,e]

theorem Trace.rank (p : Trace G A B) : Leads G A ↔ B.card = G.card := by
  apply maximal_full p.1 p.2.1
  intro d u n v
  exact ((p.2.2 d u).resolve_left n)
    (v.sub (insert_subset (mem_insert_self _ _) ((filter_subset _ _).trans (subset_insert _ _))))

theorem initial_before (l : d ≤ a) : initial (insert a B) d = initial B d := by
  simp [initial,filter_insert,not_lt.mpr l]

theorem trace_exists (G A : Mask) : ∃ B, Trace G A B := by
  induction A using Finset.induction_on_max with
  | empty => exact ⟨∅,fits_nil _,Subset.rfl,by simp⟩
  | insert d A ord ih =>
    obtain ⟨B,h⟩ := ih
    have e : initial B d = B := filter_true_of_mem fun a m => ord a (h.2.1 m)
    by_cases v : Fits G (insert d B)
    · refine ⟨insert d B,v,insert_subset (mem_insert_self _ _) (h.2.1.trans (subset_insert _ _)),
        fun a l => ?_⟩
      rcases mem_insert.mp l with rfl|b
      · exact .inl (mem_insert_self _ _)
      rcases h.2.2 a b with z|y
      · exact .inl (mem_insert_of_mem z)
      · exact .inr (by rwa [initial_before (ord a b).le])
    · refine ⟨B,h.1,h.2.1.trans (subset_insert _ _),fun a l => ?_⟩
      rcases mem_insert.mp l with rfl|b
      · exact .inr (by rwa [e])
      exact h.2.2 a b

theorem trace_iff (s : A ⊆ D) :
    Trace G A B ↔ Fits G B ∧ B ⊆ A ∧ A ⊆ ceiling G D B :=
  ⟨fun ⟨h,u,v⟩ => ⟨h,u,fun i m => mem_filter.mpr ⟨s m,v i m⟩⟩,
   fun ⟨h,u,v⟩ => ⟨h,u,fun _ m => (mem_filter.mp (v m)).2⟩⟩


def traces (G D : Mask) :=
  ((range G.card).biUnion fun i => powersetCard i (lower G D)).filter (Fits G)

theorem mem_traces : B ∈ traces G D ↔ Fits G B ∧ B ⊆ D ∧ B.card < G.card := by
  constructor
  · intro l
    obtain ⟨m,e⟩ := mem_filter.mp l
    obtain ⟨i,t,u⟩ := mem_biUnion.mp m
    obtain ⟨a,rfl⟩ := mem_powersetCard.mp u
    exact ⟨e,a.trans (filter_subset _ _),mem_range.mp t⟩
  · rintro ⟨f,s,e⟩
    exact mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨B.card,mem_range.mpr e,mem_powersetCard.mpr ⟨f.inside s,rfl⟩⟩,f⟩

theorem traces_bound (G D : Mask) :
    (traces G D).card ≤ ∑ i ∈ range G.card, (lower G D).card.choose i := by
  refine (card_filter_le _ _).trans (card_biUnion_le.trans ?_)
  exact sum_le_sum fun i _ => (card_powersetCard i _).le

theorem tile_inside (b : B ∈ traces G D) :
    B ⊆ ceiling G D B ∧ ceiling G D B ⊆ D ∧ ¬Leads G (ceiling G D B) := by
  obtain ⟨f,s,t⟩ := mem_traces.mp b
  have u : B ⊆ ceiling G D B := fun _ m => mem_filter.mpr ⟨s m,Or.inl m⟩
  have v : ceiling G D B ⊆ D := filter_subset _ _
  have j := (trace_iff v).mpr ⟨f,u,Subset.rfl⟩
  exact ⟨u,v,fun l => t.ne (j.rank.mp l)⟩

theorem tile_one (b : B ∈ traces G D) (u : B ⊆ A) (v : A ⊆ ceiling G D B) :
    Trace G A B := (trace_iff (v.trans (tile_inside b).2.1)).mpr ⟨(mem_traces.mp b).1,u,v⟩

theorem tile_partition (s : A ⊆ D) :
    ¬Leads G A ↔ ∃! B, B ∈ traces G D ∧ B ⊆ A ∧ A ⊆ ceiling G D B := by
  constructor
  · intro q
    obtain ⟨B,h⟩ := trace_exists G A
    have t : B.card < G.card := lt_of_le_of_ne h.1.card (q ∘ h.rank.mpr)
    exact ⟨B,⟨mem_traces.mpr ⟨h.1,h.2.1.trans s,t⟩,h.2.1,((trace_iff s).mp h).2.2⟩,
      fun C c => (tile_one c.1 c.2.1 c.2.2).unique h⟩
  · rintro ⟨B,⟨b,_,u⟩,_⟩ l
    exact (tile_inside b).2.2 (l.trans (sub_leads u))

end Erdos1189.Transport.Tiling
