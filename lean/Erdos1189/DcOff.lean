import Erdos1189.DcAttach

/-! An unrestricted gate admits a single setting of private controls
which is harmless for every continuation on primes and shared addresses. -/
namespace Erdos1189.Dense.Dc.Data
open Finset
open scoped Classical
noncomputable section

variable {t : Data} {v : BandSet} {i z : ℕ} {a : SmallInk} {s : LocalInk}
    {g : BandSet → Ink} {w : Word}

theorem Sound.lights (h : t.Sound) (hv : v ∈ t.V) (hi : i ∈ t.small v)
    (pa : t.SmPaid v i a) :
    ∃ r : Word, ∀ p ∈ t.F i, ∀ u : ℕ, u ≠ r p →
      ∃ c ∈ openAt (a.latch p) (t.A v i) (t.cp v p) u, c ∉ projected (a.tip p) (t.cp v p) := by
  choose! r e using fun p (hp : p ∈ t.F i) =>
    heavy_bound (a.latch p) (t.A v i) (t.cp v p) ((pa.latch p hp).trans (Nat.sub_le _ _))
  refine ⟨r,fun p hp u hu => ?_⟩
  have k := ((h.small_size _ hv _ hi).2 p hp).1
  have := pa.tip p hp
  exact outside_heavy (e p hp u hu) (by omega) _

theorem Sound.dark_arm (h : t.Sound) (hv : v ∈ t.V) (hi : i ∈ t.small v)
    (pa : t.SmPaid v i a) (free : z ∉ projected a.start (t.G v)) :
    ∃ u : Arm, ∀ y, t.Letters y → t.ArmOK v i a z u y := by
  obtain ⟨r,hr⟩ := h.lights hv hi pa
  obtain ⟨u,hu,hp⟩ := outside_image (s:=t.F i) (U:=range (t.A v i)) r
    (by rw [card_range]; exact (h.small_size _ hv _ hi).1)
  choose! c mc nc using fun p (m : p ∈ t.F i) => hr p m u (hp p m)
  refine ⟨⟨u,c⟩,fun y hy => ⟨?_,mc,?_⟩⟩
  · rw [openAt_free free]
    exact hu
  intro p m
  rw [openAt_free (nc p m)]
  exact mem_range.mpr (hy p (prime_mem (leaf_mem (band_mem hv (small_mem.mp hi).1) m)))

theorem Sound.dark_direct (h : t.Sound) (hv : v ∈ t.V) (ps : t.OwnPaid v s)
    (light : ∀ c ∈ t.direct v, c ≤ 2 * (openAt (s.feed c) (t.G v) c z).card) :
    ∃ u : Word, (∀ c ∈ t.direct v, u c ∈ openAt (s.feed c) (t.G v) c z) ∧
      ∀ p ∈ t.reduced v, u (t.C v p) ∉ projected (s.trim p) (t.C v p) := by
  let F (c : ℕ) := (t.reduced v).filter fun p => t.C v p = c
  have poss (c : ℕ) (hc : c ∈ t.direct v) :
      ∃ u ∈ openAt (s.feed c) (t.G v) c z, u ∉ (F c).biUnion (fun p => projected (s.trim p) c) := by
    have cap : ((F c).biUnion (fun p => projected (s.trim p) c)).card ≤
        ∑ p ∈ F c, t.reduction v p :=
      card_biUnion_le.trans (sum_le_sum fun p hp =>
        (projected_card _ _).trans (ps.trim _ (mem_filter.mp hp).1))
    have lb := light c hc
    have ub : 2 * (∑ p ∈ F c, t.reduction v p) < c := h.direct_size _ hv _ hc
    exact outside (by omega)
  choose! u hu no using poss
  refine ⟨u,hu,fun p hp bad => no _ (direct_mem hp) ?_⟩
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩,bad⟩

theorem Sound.dark_gate (h : t.Sound) (hv : v ∈ t.V) (ps : t.OwnPaid v s)
    (free : ¬t.Tight g v w) :
    ∃ z ∈ t.door g v w, (∀ i ∈ t.small v, z ∉ projected (s.small i).start (t.G v)) ∧
      (∀ i ∈ t.large v, ∀ j < t.J, z ∉ projected (s.digit i j) (t.G v)) ∧
      ∀ c ∈ t.direct v, c ≤ 2 * (openAt (s.feed c) (t.G v) c z).card := by
  choose! u hu using fun c (hc : c ∈ t.direct v) =>
    heavy_bound (s.feed c) (t.G v) c ((ps.feed c hc).trans (Nat.sub_le _ _))
  let A := (t.small v).biUnion fun i => projected (s.small i).start (t.G v)
  let B := (t.large v).biUnion fun i =>
    (range t.J).biUnion fun j => projected (s.digit i j) (t.G v)
  let C := (t.direct v).image u
  have aa : A.card ≤ ∑ i ∈ t.small v, (t.A v i - (t.F i).card) :=
    card_biUnion_le.trans (sum_le_sum fun i hi => (projected_card _ _).trans (ps.small i hi).start)
  have bb : B.card ≤ ∑ i ∈ t.large v, ∑ j ∈ range t.J, (t.B i j - t.m i) :=
    card_biUnion_le.trans (sum_le_sum fun i hi => card_biUnion_le.trans
      (sum_le_sum fun j hj => (projected_card _ _).trans (ps.digit i hi j (mem_range.mp hj))))
  have cc : C.card ≤ (t.direct v).card := card_image_le
  have bound : (A ∪ B ∪ C).card ≤ A.card + B.card + C.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have space := h.gate_space _ hv
  unfold Tight at free
  obtain ⟨z,hz,n⟩ := outside (U:=t.door g v w) (V:=A ∪ B ∪ C) (by omega)
  refine ⟨z,hz,?_,?_,?_⟩
  · intro i hi m
    exact n (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨i,hi,m⟩)))
  · intro i hi j hj m
    exact n (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨i,hi,mem_biUnion.mpr ⟨j,mem_range.mpr hj,m⟩⟩)))
  intro c hc
  exact hu c hc z fun e => n (mem_union_right _ (mem_image.mpr ⟨c,hc,e.symm⟩))

theorem Sound.off (h : t.Sound) (hv : v ∈ t.V) (ps : t.OwnPaid v s)
    (free : ¬t.Tight g v w) :
    ∃ q, ∀ b, t.Legal b → ∀ y, t.Letters y → t.Fine g w v s q b y := by
  obtain ⟨z,hz,sm,lg,dc⟩ := h.dark_gate hv ps free
  obtain ⟨c,hc,cp⟩ := h.dark_direct hv ps dc
  choose! a ha using fun i (hi : i ∈ t.small v) => h.dark_arm hv hi (ps.small _ hi) (sm i hi)
  refine ⟨⟨z,a,c⟩,fun b hb y hy => ⟨hz,fun i hi => ha i hi y hy,?_,hc,?_⟩⟩
  · intro i hi j hj
    rw [openAt_free (lg i hi j hj)]
    exact mem_range.mpr (hb _ (large_band hv hi) _ hj)
  intro p hp
  rw [openAt_free (cp p hp)]
  exact mem_range.mpr (hy _ (reduced_prime hv hp))

end
end Erdos1189.Dense.Dc.Data
