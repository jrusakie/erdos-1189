import Erdos1189.DcFocus

/-! Free movement of the direct controls and extra prime letters. -/
namespace Erdos1189.Dense.Dc.Data
open Finset
open scoped Classical
noncomputable section

variable (t : Data)

def CSet (s : Wire) (v : BandSet) (z k : ℕ) :=
  openAt ((s.own v).feed k) (t.G v) k z
def ESet (s : Wire) (v : BandSet) (c : Word) (p : ℕ) :=
  openAt ((s.own v).trim p) (t.C v p) p (c (t.C v p))

def DirectOK (s : Wire) (v : BandSet) (z : ℕ) (c : Word) : Prop :=
  ∀ k ∈ t.direct v, c k ∈ t.CSet s v z k
def ExtraOK (s : Wire) (v : BandSet) (c e : Word) : Prop :=
  ∀ p ∈ t.E v, e p ∈ t.ESet s v c p

def Follows (s : Wire) (v : BandSet) (c : Word) (a : ℕ → Arm) (b : Digits) (y : Word) :=
  ∀ p ∈ t.leaves, p ∉ t.E v → y p ∈ t.domain s v c a b p

variable {t} {v : BandSet} {S : Scope} {z i p : ℕ} {a : ℕ → Arm}
    {b : Digits} {s : Wire} {c e w y : Word} {g : BandSet → Ink}

theorem mem_red_extra (hp : p ∈ t.E v) : p ∈ t.reduced v := mem_union_left _ hp

theorem Sound.move_control (h : t.Sound) (pay : t.WirePaid s) (hv : v ∈ t.V) (z : ℕ) :
    ∃ c, t.DirectOK s v z c := by
  have a (k : ℕ) (hk : k ∈ t.direct v) : (t.CSet s v z k).Nonempty :=
    openAt_some (((pay.own _ hv).feed k hk).trans_lt
      (by have := h.c_pos hv hk; omega)) _ _
  choose! c m using a
  exact ⟨c,m⟩

theorem Sound.move_extra (h : t.Sound) (pay : t.WirePaid s) (hv : v ∈ t.V) (c : Word) :
    ∃ e, t.ExtraOK s v c e := by
  have a (p : ℕ) (hp : p ∈ t.E v) : (t.ESet s v c p).Nonempty :=
    openAt_some (((pay.own _ hv).trim _ (mem_red_extra hp)).trans_lt
      (h.direct_lt hv (mem_red_extra hp))) _ _
  choose! e m using a
  exact ⟨e,m⟩

theorem DirectOK.move (h : t.DirectOK s v z c) {k u : ℕ} (hu : u ∈ t.CSet s v z k) :
    t.DirectOK s v z (Function.update c k u) := by
  intro i hi
  by_cases eq : i = k
  · simpa [eq] using hu
  simpa [eq] using h i hi

theorem ExtraOK.move (h : t.ExtraOK s v c e) {u : ℕ} (hu : u ∈ t.ESet s v c p) :
    t.ExtraOK s v c (Function.update e p u) := by
  intro q hq
  by_cases eq : q = p
  · simpa [eq] using hu
  simpa [eq] using h q hq

theorem Follows.common (m : t.Follows s v c a b y) (h : t.Sound) (hv : v ∈ t.V) :
    t.CommonOK s b y := by
  intro i hi p hp j hj
  have q := m p (leaf_mem (large_mem.mp hi).1 hp) (h.ext_leaf hv hi hp)
  rw [h.domain_big hi hp] at q
  exact saved_each (mem_sdiff.mp q).1 hj

theorem Focus.fine (f : t.Focus s v S z a b) (h : t.Sound) (hv : v ∈ t.V)
    (hs : S ∈ prefixes t.F v) (gate : z ∈ t.door g v w)
    (ctrl : t.DirectOK s v z c) (ex : t.ExtraOK s v c y)
    (m : t.Follows s v c a b y) : t.Fine g w v (s.own v) ⟨z,a,c⟩ b y := by
  refine ⟨gate,?_,?_,ctrl,?_⟩
  · intro i hi
    have vi := (small_mem.mp hi).1
    obtain ⟨p,hp,sp,_⟩ := pref_point hs vi
    have aim := f.sm i hi p hp sp
    refine ⟨aim.start,aim.latch,?_⟩
    intro q hq
    have eq := m q (leaf_mem (band_mem hv vi) hq) (h.no_extra hv vi hq)
    rw [h.domain_small hv hi hq] at eq
    exact eq
  · intro i hi
    obtain ⟨p,hp,sp,_⟩ := pref_point hs (large_mem.mp hi).1
    exact (f.lg i hi p hp sp).allowed
  intro p hp
  rcases mem_union.mp hp with he|hl
  · exact ex _ he
  obtain ⟨i,hi,pi⟩ := mem_biUnion.mp (mem_filter.mp hl).1
  have vi := (large_mem.mp hi).1
  have eq := m p (leaf_mem (band_mem hv vi) pi) (h.no_extra hv vi pi)
  rw [h.domain_big (large_band hv hi) pi] at eq
  exact bigDomain_safe eq hp

theorem Focus.strike {r : Scene} {f : BandSet → Word} {W : Finset Word}
    (point : t.Focus r.wire v S z a b) (h : t.Sound) (ad : t.Admissible r)
    (cov : Covers (t.rows r)) (sig : t.Signals r.cycles W)
    (sites : t.Sites r.pure r.gates W f) (hv : v ∈ t.V) (hs : S ∈ prefixes t.F v)
    (gate : z ∈ t.door r.gates v (f v)) (ctrl : t.DirectOK r.wire v z c)
    (hy : t.Letters y) (ex : t.ExtraOK r.wire v c y) (m : t.Follows r.wire v c a b y) :
    t.Outcome r (f v) y := by
  have d := point.legal hs
  have allv (u : BandSet) (hu : u ∈ t.V) : ∃ q, t.Fine r.gates (f v) u (r.wire.own u) q b y := by
    by_cases eq : u = v
    · subst u
      exact ⟨_,point.fine h hv hs gate ctrl ex m⟩
    obtain ⟨q,hq⟩ := h.off hu (ad.wire.own _ hu) (sites.off v hv u hu eq)
    exact ⟨q,hq b d y hy⟩
  choose! q hq using allv
  exact h.impact (q:=q) ad cov sig (sites.mem _ hv) (sites.clear _ hv) d hy (m.common h hv) hq

end
end Erdos1189.Dense.Dc.Data
