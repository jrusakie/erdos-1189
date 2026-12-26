import Erdos1189.DcCritical

/-!
Two anchors suffice on every cycle. Only one type needs to see every marker
across its terminals. The guard rows and the marker-only rows can all use
the same, much smaller, set of marker coordinates.

We transport a putative covering to the unmodified plan, using a chosen
pair of surviving words per cycle. The original triangular argument then
fixes one marker word. Restoring any missing cycle row at precisely this
word contradicts the same conclusion for the enlarged covering.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Erdos1189.Dense.Dc.Data
open Finset
open scoped Classical
noncomputable section

variable (t : Data)

/-- The change affects only the two stocks that used to read all markers. -/
def anchorPlan (A : Scope) : Stock :=
  t.circuits + block A (2 ^ t.l - t.V.card) +
    (∑ v ∈ t.V, block (insert (t.G v) A) (t.G v - 1)) + t.wireStock + t.terminals

def anchorRows (A : Scope) (r : Scene) : Loaded :=
  r.cycles + paint A r.pure + (∑ v ∈ t.V, paint (insert (t.G v) A) (r.gates v)) +
    t.wireRows r.wire + ∑ v ∈ t.V, ∑ S ∈ prefixes t.F v, r.table v S

/-- Different markers need not occur in the same terminal. -/
def SeesAll (v : BandSet) : Prop :=
  ∀ p ∈ t.M, ∃ S ∈ prefixes t.F v, ∃ T ∈ t.U v S, p ∈ T

/-- A binary grid inside the complement of the actual cycle rows. -/
structure PairGrid (R : Loaded) (e : Word → Word) : Prop where
  validOn : ∀ u ∈ t.bits, ∀ p ∈ t.M, e u p < p
  clear : ∀ u ∈ t.bits, ∀ x, Match t.M x (e u) → Avoids R x
  separate : ∀ u ∈ t.bits, ∀ v ∈ t.bits, ∀ S : Scope, Reads t.l t.f S →
    Match S (e u) (e v) → u = v

variable {t} {R : Loaded} {A S : Scope} {r : Scene} {e : Word → Word}
    {x y u : Word} {v : BandSet}

theorem Sound.pairGrid (h : t.Sound) (pay : FitsIn t.circuits R) :
    ∃ e, t.PairGrid R e := by
  obtain ⟨C,rfl,pr⟩ := split_sum pay
  have len (i : ℕ) (hi : i ∈ range t.l) : 2 ≤ (t.f i).card :=
    le_trans (by decide : 2 ≤ 3) (h.cycles.1 i (mem_range.mp hi))
  choose! a ha b hb thin using fun i (hi : i ∈ range t.l) =>
    cycle_pair (pr i hi) (len i hi)
      (fun p hp => h.marker_size p (cycle_sub (mem_range.mp hi) hp))
  let z (u : Word) (i : ℕ) := if u i = 0 then a i else b i
  have mem (u : Word) (i : ℕ) (hi : i ∈ range t.l) :
      z u i ∈ survivors (t.f i) (C i) := by
    unfold z
    split
    · exact ha i hi
    exact hb i hi
  refine ⟨fun u => t.glue (z u),?_,?_,?_⟩
  · intro u _ p hp
    obtain ⟨i,hi,pi⟩ := mem_M.mp hp
    rw [h.glue_eq hi pi]
    exact mem_range.mp (box_on (mem_survivors.mp (mem u i (mem_range.mpr hi))).1 p pi)
  · intro u _ x m
    refine avoid_sum.mpr fun i hi => (mem_survivors.mp (mem u i hi)).2 x ?_
    intro p hp
    exact (m _ (cycle_sub (mem_range.mp hi) hp)).trans (h.glue_eq (mem_range.mp hi) hp (z u))
  intro u hu v hv T read eq
  refine box_ext hu hv ?_
  intro i hi
  have a2 := mem_range.mp (box_on hu i hi)
  have b2 := mem_range.mp (box_on hv i hi)
  by_contra ne
  refine (thin i hi).no_match inter_subset_right (read i (mem_range.mp hi)) ?_
  intro p hp
  obtain ⟨pt,pi⟩ := mem_inter.mp hp
  have val := eq p pt
  rw [h.glue_eq (mem_range.mp hi) pi, h.glue_eq (mem_range.mp hi) pi] at val
  rcases (show u i = 0 ∧ v i ≠ 0 ∨ u i ≠ 0 ∧ v i = 0 by omega) with ⟨l,m⟩|⟨l,m⟩
  · simpa only [z,ite_eq_left l,ite_eq_right m] using val
  simpa only [z,ite_eq_right l,ite_eq_left m] using val.symm

/-- The marker target of an old row has at most one preimage in the grid.
Use an impossible mark if there is none. Nonmarkers retain their letters. -/
def recode (t : Data) (e : Word → Word) (S : Scope) (y : Word) : Word :=
  overlay t.M (if h : ∃ u ∈ t.bits, Match S (e u) y then t.sign h.choose else id) y

theorem PairGrid.encode (g : t.PairGrid R e) (hu : u ∈ t.bits)
    (read : Reads t.l t.f S) (m : Match S (e u) y) :
    Match t.M (t.sign u) (t.recode e S y) := by
  have hit : ∃ z ∈ t.bits, Match S (e z) y := ⟨u,hu,m⟩
  have eq := g.separate _ hit.choose_spec.1 u hu _ read
    (match_trans hit.choose_spec.2 (match_symm m))
  intro p hp
  simp only [recode,overlay,hp,ite_true,dite_eq_left hit,eq]

theorem Sound.decode (gSound : t.Sound) (hu : u ∈ t.bits)
    (valid : ∀ p ∈ t.M, t.sign u p < p) (sub : S ⊆ t.M) (read : Reads t.l t.f S)
    (m : Match S (t.sign u) (t.recode e S y)) : Match S (e u) y := by
  by_cases hit : ∃ z ∈ t.bits, Match S (e z) y
  · have eq : u = hit.choose := by
      refine box_ext hu hit.choose_spec.1 ?_
      intro i hi
      obtain ⟨p,hp⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
        (read i (mem_range.mp hi)))
      obtain ⟨a,b⟩ := mem_inter.mp hp
      have idx : t.cycleIndex p = i := gSound.glue_eq (mem_range.mp hi) b (fun j _ => j)
      simpa only [recode,overlay,sub a,ite_true,dite_eq_left hit,sign,idx] using m p a
    rw [eq]
    exact hit.choose_spec.2
  intro p hp
  have impossible : t.sign u p = p := by
    simpa only [recode,overlay,sub hp,ite_true,dite_eq_right hit,id_eq] using m p hp
  exact False.elim ((valid p (sub hp)).ne impossible)

def transcribe (t : Data) (e : Word → Word) (b : Scope × Word) :=
  (b.1, t.recode e (b.1 ∩ t.M) b.2)

def model (t : Data) (A : Scope) (r : Scene) (C : Loaded) (e : Word → Word) : Scene where
  cycles := C
  pure := r.pure.map (t.recode e A)
  gates v := (r.gates v).map (t.recode e A)
  wire := r.wire
  table v S := (r.table v S).map (t.transcribe e)

theorem model_fst (t : Data) (e : Word → Word) (L : Loaded) :
    (L.map (t.transcribe e)).map Prod.fst = L.map Prod.fst := by
  rw [Multiset.map_map]
  rfl

theorem Admissible.model {C : Loaded} (ad : t.Admissible r) (cap : FitsIn t.circuits C) :
    t.Admissible (t.model A r C e) := by
  refine ⟨cap,?_,?_,ad.wire,?_⟩
  · simpa only [Data.model,Multiset.card_map] using ad.pure
  · intro v hv
    simpa only [Data.model,Multiset.card_map] using ad.gates v hv
  intro v hv T ht
  simpa only [FitsIn,Data.model,model_fst] using ad.terms v hv T ht

theorem Sound.wire_transfer (h : t.Sound) {s : Wire} (same : ∀ p ∉ t.M, x p = y p)
    (miss : Avoids (t.wireRows s) x) : Avoids (t.wireRows s) y := by
  have move {p q : ℕ} {L : Ink} (np : p ∉ t.M) (nq : q ∉ t.M)
      (a : Avoids (paint {p,q} L) x) : Avoids (paint {p,q} L) y := by
    refine avoid_paint.mpr fun w hw m => (avoid_paint.mp a) w hw ?_
    exact match_trans (match_pair.mpr ⟨same p np,same q nq⟩) m
  have key (k : Key) (m : t.Used k) : t.key k ∉ t.M :=
    fun p => h.aux_free k m (mem_union_left _ p)
  have leaf (p : ℕ) (m : p ∈ t.primes) : p ∉ t.M := disjoint_right.mp h.apart m
  obtain ⟨a,b⟩ := avoid_add.mp miss
  refine avoid_add.mpr ⟨avoid_sum.mpr fun v hv => ?_,avoid_sum.mpr fun i hi =>
    avoid_sum.mpr fun p hp => avoid_sum.mpr fun j hj => ?_⟩
  · obtain ⟨own,dir⟩ := avoid_add.mp (avoid_sum.mp a v hv)
    obtain ⟨sm,dig⟩ := avoid_add.mp own
    obtain ⟨feed,trim⟩ := avoid_add.mp dir
    have vg : t.G v ∉ t.M := key (.gate v) hv
    refine avoid_add.mpr ⟨avoid_add.mpr ⟨avoid_sum.mpr fun i hi => ?_,
      avoid_sum.mpr fun i hi => avoid_sum.mpr fun j hj => ?_⟩,
      avoid_add.mpr ⟨avoid_sum.mpr fun c hc => ?_,avoid_sum.mpr fun p hp => ?_⟩⟩
    · obtain ⟨st,all⟩ := avoid_add.mp (avoid_sum.mp sm i hi)
      have va : t.A v i ∉ t.M := key (.small v i) ⟨hv,hi⟩
      refine avoid_add.mpr ⟨move vg va st,avoid_sum.mpr fun p hp => ?_⟩
      obtain ⟨latch,tip⟩ := avoid_add.mp (avoid_sum.mp all p hp)
      have vc : t.cp v p ∉ t.M :=
        key (.localLeaf v p) ⟨hv,mem_biUnion.mpr ⟨i,hi,hp⟩⟩
      exact avoid_add.mpr ⟨move va vc latch,move vc
        (leaf _ (prime_mem (leaf_mem (band_mem hv (small_mem.mp hi).1) hp))) tip⟩
    · exact move vg (key (.digit i j) ⟨large_band hv hi,mem_range.mp hj⟩)
        (avoid_sum.mp (avoid_sum.mp dig i hi) j hj)
    · exact move vg (key (.direct v c) ⟨hv,hc⟩) (avoid_sum.mp feed c hc)
    exact move (key (.direct v (t.C v p)) ⟨hv,direct_mem hp⟩)
      (leaf p (reduced_prime hv hp)) (avoid_sum.mp trim p hp)
  exact move (key (.digit i j) ⟨hi,mem_range.mp hj⟩)
    (leaf p (prime_mem (leaf_mem (large_mem.mp hi).1 hp)))
    (avoid_sum.mp (avoid_sum.mp (avoid_sum.mp b i hi) p hp) j hj)

theorem Sound.model_covers {C : Loaded} (h : t.Sound) (ad : t.Admissible r)
    (sub : A ⊆ t.M) (read : Reads t.l t.f A) (cov : Covers (t.anchorRows A r))
    (binary : ∀ x, Valid x → Avoids C x → ∃ u ∈ t.bits, Match t.M x (t.sign u))
    (g : t.PairGrid r.cycles e) : Covers (t.rows (t.model A r C e)) := by
  intro x vx
  by_contra miss
  change Avoids (t.rows (t.model A r C e)) x at miss
  obtain ⟨base,table⟩ := avoid_add.mp miss
  obtain ⟨stage,wire⟩ := avoid_add.mp base
  obtain ⟨first,gates⟩ := avoid_add.mp stage
  obtain ⟨cycles,pure⟩ := avoid_add.mp first
  obtain ⟨u,hu,eq⟩ := binary x vx cycles
  let y := overlay t.M (e u) x
  have off (p : ℕ) (hp : p ∉ t.M) : x p = y p := by simp [y,overlay,hp]
  have vy : Valid y := by
    intro p hp
    by_cases m : p ∈ t.M
    · simpa only [y,overlay,m,ite_true] using g.validOn u hu p m
    rw [←off p m]
    exact vx p hp
  have on : Match t.M y (e u) := overlay_on _ _ _
  have encode (z : Word) (m : Match A y z) : Match t.M x (t.recode e A z) :=
    match_trans eq (g.encode hu read (match_trans (match_symm (match_mono sub on)) m))
  suffices Avoids (t.anchorRows A r) y from this (cov y vy)
  refine avoid_add.mpr ⟨avoid_add.mpr ⟨avoid_add.mpr ⟨avoid_add.mpr
    ⟨g.clear _ hu _ on,avoid_paint.mpr ?_⟩,avoid_sum.mpr fun v hv => avoid_paint.mpr ?_⟩,
    h.wire_transfer off wire⟩,avoid_sum.mpr fun v hv => avoid_sum.mpr fun T ht => ?_⟩
  · intro z hz m
    exact (avoid_paint.mp pure) _ (Multiset.mem_map.mpr ⟨z,hz,rfl⟩) (encode z m)
  · intro z hz m
    refine (avoid_paint.mp (avoid_sum.mp gates v hv)) _ (Multiset.mem_map.mpr
      ⟨z,hz,rfl⟩) ?_
    intro p hp
    rcases mem_insert.mp hp with rfl|a
    · have n : t.G v ∉ t.M :=
        fun q => h.aux_free (.gate v) hv (mem_union_left _ q)
      simpa only [recode,overlay,n,ite_false] using
        (off _ n).trans (m _ (mem_insert_self ..))
    exact encode z (match_mono (subset_insert _ _) m) p a
  rintro ⟨b,hb,m⟩
  have support := (ad.supports h hv ht hb).2.2
  have read' : Reads t.l t.f (b.1 ∩ t.M) := by
    intro i hi
    refine (support i hi).trans (card_le_card ?_)
    intro p hp
    obtain ⟨bp,pi⟩ := mem_inter.mp hp
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨bp,cycle_sub hi pi⟩,pi⟩
  have enc := match_trans eq (g.encode hu read' (y:=b.2)
    (match_trans (match_symm (match_mono inter_subset_right on))
      (match_mono inter_subset_left m)))
  refine (avoid_sum.mp (avoid_sum.mp table v hv) T ht)
    ⟨t.transcribe e b,Multiset.mem_map.mpr ⟨b,hb,rfl⟩,?_⟩
  intro p hp
  by_cases a : p ∈ t.M
  · exact enc p a
  simpa only [transcribe,recode,overlay,a,ite_false] using (off p a).trans (m p hp)

/-- The selected word, recovered from the original marks, survives every
cycle row. It is the same on all markers for any second choice of grid. -/
def RigidWord (t : Data) (r : Scene) (v : BandSet) (w : Word) : Prop :=
  (∀ x, Match t.M x w → Avoids r.cycles x) ∧
  ∀ S ∈ prefixes t.F v, Full (t.U v S) (r.table v S) ∧
    ∀ b ∈ r.table v S, Match (b.1 ∩ t.M) w b.2

theorem Sound.force_anchors (h : t.Sound) (ad : t.Admissible r)
    (sub : A ⊆ t.M) (read : Reads t.l t.f A) (cov : Covers (t.anchorRows A r))
    (hv : v ∈ t.V) :
    r.pure.card = 2 ^ t.l - t.V.card ∧
    (∀ a ∈ t.V, (r.gates a).card = t.G a - 1) ∧
    Full t.wireStock (t.wireRows r.wire) ∧
    (∀ a ∈ t.V, ∀ T ∈ prefixes t.F a, Full (t.U a T) (r.table a T)) ∧
    ∃ w, t.RigidWord r v w := by
  obtain ⟨e,g⟩ := h.pairGrid ad.circuits
  obtain ⟨C,pay,bin⟩ := h.binary
  let s := t.model A r C e
  have ok : t.Admissible s := ad.model pay
  have cover : Covers (t.rows s) := h.model_covers ad sub read cov bin g
  obtain ⟨W,sig⟩ := h.signals ok.circuits
  obtain ⟨_,pure,f,sites⟩ := sig.capture ok.gates ok.pure h.ample
    (fun _ hw p => h.occupied ok cover sig hw p)
  have st : t.Stage s W f := ⟨h,ok,cover,sig,sites⟩
  have full (a : BandSet) (ha : a ∈ t.V) (T : Scope) (ht : T ∈ prefixes t.F a) :
      Full (t.U a T) (r.table a T) := by
    simpa only [s,model,Full,model_fst] using (st.fullLocked ha (st.induct a ha)).1 T ht
  refine ⟨?_,?_,st.wire_full,full,?_⟩
  · simpa only [s,model,Multiset.card_map] using pure
  · intro a ha
    have big := door_size (t:=t) s.gates a (f a)
    have one := st.gate_unique ha
    have small := ok.gates a ha
    have eq : (s.gates a).card = t.G a - 1 := by omega
    simpa only [s,model,Multiset.card_map] using eq
  have mw := st.sites.mem v hv
  let x := overlay t.M (f v) 0
  have mx : Match t.M x (f v) := overlay_on _ _ _
  have val : Valid x := by
    intro p hp
    by_cases q : p ∈ t.M
    · rw [mx p q]
      exact sig.validOn _ mw p q
    simpa [x,overlay,q] using hp
  obtain ⟨u,hu,mu⟩ := bin x val (sig.avoids _ mw x mx)
  have vu : ∀ p ∈ t.M, t.sign u p < p := by
    intro p hp
    rw [←mu p hp]
    exact val p (by have := h.marker_size _ hp; omega)
  refine ⟨e u,g.clear _ hu,fun T ht => ⟨full _ hv _ ht,?_⟩⟩
  intro b hb
  have lock := (st.fullLocked hv (st.induct v hv)).2 T ht
    (t.transcribe e b) (Multiset.mem_map.mpr ⟨b,hb,rfl⟩)
  have read' : Reads t.l t.f (b.1 ∩ t.M) := by
    intro i hi
    refine ((ad.supports h hv ht hb).2.2 i hi).trans (card_le_card ?_)
    intro p hp
    obtain ⟨bp,pi⟩ := mem_inter.mp hp
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨bp,cycle_sub hi pi⟩,pi⟩
  exact h.decode hu vu inter_subset_right read'
    (match_trans (match_mono inter_subset_right (match_trans (match_symm mu) mx)) lock)

theorem Sound.anchor_needs (h : t.Sound) (sub : A ⊆ t.M) (read : Reads t.l t.f A)
    (hv : v ∈ t.V) (all : t.SeesAll v) : Needs (t.anchorPlan A) := by
  intro R pay cov
  obtain ⟨P,Q,rfl,hp,hq⟩ := split_add (show FitsIn (t.anchorPlan A) R from pay)
  obtain ⟨D,E,rfl,hd,he⟩ := split_add hp
  obtain ⟨B,C,rfl,hb,hc⟩ := split_add hd
  obtain ⟨F,H,rfl,hf,hh⟩ := split_add hb
  obtain ⟨L,rfl,hl⟩ := split_block hh
  obtain ⟨g,rfl,hg⟩ := split_blocks hc
  obtain ⟨s,rfl,hs⟩ := split_wire he
  obtain ⟨q,rfl,hk⟩ := split_table hq
  let r : Scene := ⟨F,L,g,s,q⟩
  have ad : t.Admissible r := ⟨hf,hl,hg,hs,hk⟩
  obtain ⟨pure,gates,wire,tab,w,hw⟩ := h.force_anchors ad sub read cov hv
  have cyc : Full t.circuits F := by
    by_contra miss
    obtain ⟨T,ht⟩ := add_missing hf miss w
    let r' : Scene := {r with cycles := (T,w) ::ₘ F}
    have ad' : t.Admissible r' := ⟨ht,hl,hg,hs,hk⟩
    have more : Covers (t.anchorRows A r') := by
      have eq : t.anchorRows A r' = (T,w) ::ₘ t.anchorRows A r := by
        simp only [anchorRows,r',r,Multiset.cons_add]
      rw [eq]
      intro x vx
      obtain ⟨b,mem,hit⟩ := cov x vx
      exact ⟨b,Multiset.mem_cons_of_mem mem,hit⟩
    obtain ⟨_,_,_,_,z,hz⟩ := h.force_anchors ad' sub read more hv
    have same : Match t.M w z := by
      intro p hp
      obtain ⟨S,hs,B,m,n⟩ := all p hp
      obtain ⟨b,mb,eq⟩ := Multiset.mem_map.mp (Multiset.mem_of_le (hw.2 S hs).1 m)
      have inb : p ∈ b.1 ∩ t.M := mem_inter.mpr ⟨eq.symm ▸ n,hp⟩
      exact ((hw.2 S hs).2 b mb _ inb).trans ((hz.2 S hs).2 b mb _ inb).symm
    exact hz.1 w same ⟨(T,w),Multiset.mem_cons_self _ _,match_refl _ _⟩
  exact full_add (full_add (full_add (full_add cyc (full_block pure))
    (full_sum fun a ha => full_block (gates a ha))) wire)
    (full_sum fun a ha => full_sum (tab a ha))

theorem Sound.anchor_can (h : t.Sound) (sub : A ⊆ t.M) : Can (t.anchorPlan A) := by
  obtain ⟨R,pay,cov⟩ := h.can
  have eq : t.plan = t.circuits + t.markerOnly + t.gates + t.wireStock + t.terminals := by
    simp only [plan,wireStock,add_assoc]
  rw [eq] at pay
  obtain ⟨P,Q,rfl,hp,hq⟩ := split_add pay
  obtain ⟨D,E,rfl,hd,he⟩ := split_add hp
  obtain ⟨B,C,rfl,hb,hc⟩ := split_add hd
  obtain ⟨F,H,rfl,hf,hh⟩ := split_add hb
  obtain ⟨L,rfl,hl⟩ := split_block hh
  obtain ⟨g,rfl,hg⟩ := split_gates hc
  let doors := ∑ v ∈ t.V, paint (insert (t.G v) A) (g v)
  have cap : FitsIn (∑ v ∈ t.V, block (insert (t.G v) A) (t.G v - 1)) doors :=
    fit_sum fun v hv => fit_block (hg v hv)
  refine ⟨F + paint A L + doors + E + Q,
    fit_add (fit_add (fit_add (fit_add hf (fit_block hl)) cap) he) hq,?_⟩
  intro x vx
  by_contra miss
  obtain ⟨b,q⟩ := avoid_add.mp miss
  obtain ⟨c,m⟩ := avoid_add.mp b
  obtain ⟨d,a⟩ := avoid_add.mp c
  obtain ⟨f,l⟩ := avoid_add.mp d
  suffices Avoids (F + paint t.M L + t.doorRows g + E + Q) x from this (cov x vx)
  exact avoid_add.mpr ⟨avoid_add.mpr ⟨avoid_add.mpr ⟨avoid_add.mpr
    ⟨f,avoid_paint.mpr fun y hy z => (avoid_paint.mp l) y hy (match_mono sub z)⟩,
    avoid_sum.mpr fun v hv => avoid_paint.mpr fun y hy z =>
      (avoid_paint.mp (avoid_sum.mp a v hv)) y hy (match_mono (insert_subset_insert _ sub) z)⟩,
      m⟩,q⟩

/-- Finite change of marker supports, allowing all residues to be chosen anew. -/
theorem Sound.anchor_critical (h : t.Sound) (sub : A ⊆ t.M) (read : Reads t.l t.f A)
    (hv : v ∈ t.V) (all : t.SeesAll v) : Critical (t.anchorPlan A) :=
  ⟨h.anchor_can sub,h.anchor_needs sub read hv all⟩

end
end Erdos1189.Dense.Dc.Data
