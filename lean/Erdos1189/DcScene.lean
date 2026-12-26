import Erdos1189.DcAddress

/-! Any marking of a substock gives the data of a scene. Having avoided
the controls, a surviving word forces the use of an aligned terminal. -/
namespace Erdos1189.Dense.Dc.Data
open Finset
open scoped Classical
noncomputable section

structure Scene where
  cycles : Loaded
  pure : Ink
  gates : BandSet → Ink
  wire : Wire
  table : Table

variable (t : Data)

def rows (r : Scene) : Loaded :=
  r.cycles + paint t.M r.pure + t.doorRows r.gates + t.wireRows r.wire +
  ∑ v ∈ t.V, ∑ S ∈ prefixes t.F v, r.table v S

structure Admissible (r : Scene) : Prop where
  circuits : FitsIn t.circuits r.cycles
  pure : r.pure.card ≤ 2^t.l - t.V.card
  gates : t.GatePaid r.gates
  wire : t.WirePaid r.wire
  terms : t.Paid r.table

def Aligned (w y : Word) (v : BandSet) (u : Scope × Word) : Prop :=
  Match (u.1 ∩ t.M) w u.2 ∧ Match (u.1 ∩ t.E v) y u.2

def Outcome (r : Scene) (w y : Word) : Prop :=
  ∃ v ∈ t.V, ∃ S ∈ prefixes t.F v, ∃ u ∈ r.table v S,
     t.Aligned w y v u ∧ Match S y u.2

variable {t} {r : Scene} {R : Loaded} {v : BandSet} {S : Scope} {u : Scope × Word}
  {W : Finset Word} {w y : Word} {b : Digits} {q : BandSet → Dial}

theorem split_scene (h : FitsIn t.plan R) :
    ∃ r : Scene, t.rows r = R ∧ t.Admissible r := by
  have eq : t.plan = t.circuits + t.markerOnly + t.gates + t.wireStock + t.terminals := by
    simp only [plan,wireStock,add_assoc]
  rw [eq] at h
  obtain ⟨A,B,rfl,ha,hb⟩ := split_add h
  obtain ⟨C,D,rfl,hc,hd⟩ := split_add ha
  obtain ⟨E,F,rfl,he,hf⟩ := split_add hc
  obtain ⟨G,H,rfl,hg,hh⟩ := split_add he
  obtain ⟨L,rfl,hl⟩ := split_block hh
  obtain ⟨g,rfl,x⟩ := split_gates hf
  obtain ⟨s,rfl,a⟩ := split_wire hd
  obtain ⟨p,rfl,z⟩ := split_table hb
  exact ⟨⟨G,L,g,s,p⟩,rfl,hg,hl,x,a,z⟩

theorem Admissible.supports (h : t.Admissible r) (ht : t.Sound)
    (hv : v ∈ t.V) (hs : S ∈ prefixes t.F v) (hu : u ∈ r.table v S) :
    S ⊆ u.1 ∧ u.1 ⊆ S ∪ t.M ∪ t.E v ∧ Reads t.l t.f u.1 :=
  ht.reads _ hv _ hs _ (Multiset.mem_of_le (h.terms _ hv _ hs) (Multiset.mem_map.mpr ⟨u,hu,rfl⟩))

theorem Sound.impact (ht : t.Sound) (ad : t.Admissible r) (cov : Covers (t.rows r))
    (sig : t.Signals r.cycles W) (hw : w ∈ W) (pure : EmptyAt t.M r.pure w)
    (hb : t.Legal b) (hy : t.Letters y) (hc : t.CommonOK r.wire b y)
    (hf : ∀ v ∈ t.V, t.Fine r.gates w v (r.wire.own v) (q v) b y) :
    t.Outcome r w y := by
  obtain ⟨x,vx,mx,my,gate,wire⟩ := ht.attach (sig.validOn _ hw) hb hy hc hf
  have cp : Avoids (r.cycles + paint t.M r.pure + t.doorRows r.gates + t.wireRows r.wire) x := by
    refine avoid_add.mpr ⟨avoid_add.mpr ⟨avoid_add.mpr
      ⟨sig.avoids _ hw _ mx,avoid_paint.mpr ?_⟩,gate⟩,wire⟩
    exact fun z hz m => pure _ hz (match_trans (match_symm mx) m)
  obtain ⟨u,mem,hit⟩ := cov x vx
  have a := (Multiset.mem_add.mp mem).resolve_left (fun h => cp ⟨u,h,hit⟩)
  obtain ⟨v,hv,m⟩ := Multiset.mem_sum.mp a
  obtain ⟨S,hs,hu⟩ := Multiset.mem_sum.mp m
  have l := (ad.supports ht hv hs hu).1
  refine ⟨v,hv,S,hs,u,hu,⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨m,n⟩ := mem_inter.mp hp
    exact (mx p n).symm.trans (hit p m)
  · intro p hp
    obtain ⟨m,n⟩ := mem_inter.mp hp
    exact (my p (extra_prime hv n)).symm.trans (hit p m)
  intro p hp
  exact (my p (prime_mem (pref_leaves hv hs hp))).symm.trans (hit p (l hp))

theorem Sound.pref_nonempty (ht : t.Sound) (hv : v ∈ t.V) (hs : S ∈ prefixes t.F v) :
    S.Nonempty := by
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (ht.good.length v hv))
  obtain ⟨p,_,hp,_⟩ := pref_point hs hi
  exact ⟨p,hp⟩

theorem Sound.neutral (ht : t.Sound) (ad : t.Admissible r) :
    ∃ b y, t.Legal b ∧ t.Letters y ∧ t.CommonOK r.wire b y ∧ ∀ w, ¬t.Outcome r w y := by
  choose! b lb rb using fun i (hi : i ∈ t.large t.bands) => ht.free_band ad.wire hi
  let A (p : ℕ) := if t.which p ∈ t.large t.bands then
                    t.saved r.wire (t.which p) p (b (t.which p)) else range p
  have eq (i : ℕ) (hi : i ∈ t.bands) (p : ℕ) (hp : p ∈ t.F i) :
      A p = if i ∈ t.large t.bands then t.saved r.wire i p (b i) else range p := by
    simp [A,ht.which_eq hi hp]
  have wide (p : ℕ) (hp : p ∈ t.leaves) : p ≤ 8*t.J*(A p).card := by
    obtain ⟨i,hi,m⟩ := mem_biUnion.mp hp
    rw [eq i hi p m]
    split
    · rename_i h
      exact (rb i h p m).trans (Nat.mul_le_mul_right _ (by omega))
    rw [card_range]
    exact Nat.le_mul_of_pos_left _ (by have := ht.J_pos; omega)
  obtain ⟨y,hy,esc⟩ := ht.avoid ad.terms (H:=∅) (Or.inl rfl) (Finset.Subset.refl _) wide
  refine ⟨b,y,lb,?_,?_,?_⟩
  · intro p hp
    by_cases h : p ∈ t.leaves
    · have a := box_on hy p h
      unfold A at a
      split at a
      · exact (spare_mem.mp a).1
      exact mem_range.mp a
    rw [box_off hy p h]
    exact lt_of_lt_of_le (by decide : (default : ℕ) < 2) (ht.prime_size _ hp)
  · intro i hi p hp j hj
    have e := (large_mem.mp hi).1
    have m := box_on hy p (leaf_mem e hp)
    rw [eq i e p hp,ite_eq_left hi] at m
    exact saved_each m hj
  rintro w ⟨v,hv,S,hs,u,hu,_,m⟩
  have n := esc v hv S hs
  rw [sdiff_empty] at n
  exact n (ht.pref_nonempty hv hs) (pref_leaves hv hs) u.2
    (Multiset.mem_map.mpr ⟨u,hu,rfl⟩) m

theorem Sound.occupied (ht : t.Sound) (ad : t.Admissible r) (cov : Covers (t.rows r))
    (sig : t.Signals r.cycles W) (hw : w ∈ W) (pure : EmptyAt t.M r.pure w) :
    ∃ v ∈ t.V, t.Tight r.gates v w := by
  by_contra! h
  choose! q hq using fun v (hv : v ∈ t.V) => ht.off hv (ad.wire.own v hv) (h v hv)
  obtain ⟨b,y,hb,hy,c,fail⟩ := ht.neutral ad
  exact fail w (ht.impact (q:=q) ad cov sig hw pure hb hy c fun v hv => hq v hv b hb y hy)

end
end Erdos1189.Dense.Dc.Data
