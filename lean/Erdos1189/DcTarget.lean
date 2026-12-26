import Erdos1189.DcDirect

/-! The triangular step. Fixing every extra of v costs no free leaf in
any prefix of rank at least that of v. All earlier terminals are locked
to different marker words. -/
namespace Erdos1189.Dense.Dc.Data
open Finset
open scoped Classical
noncomputable section

variable (t : Data)

def Locked (r : Scene) (f : BandSet → Word) (v : BandSet) : Prop :=
  ∀ S ∈ prefixes t.F v, ∀ u ∈ r.table v S, Match (u.1 ∩ t.M) (f v) u.2
def Earlier (r : Scene) (f : BandSet → Word) (v : BandSet) : Prop :=
  ∀ w ∈ t.V, t.rank w < t.rank v → t.Locked r f w

structure Stage (r : Scene) (W : Finset Word) (f : BandSet → Word) : Prop where
  ok : t.Sound
  ad : t.Admissible r
  cov : Covers (t.rows r)
  sig : t.Signals r.cycles W
  sites : t.Sites r.pure r.gates W f

def Guard (r : Scene) (v : BandSet) (S : Scope) (y : Word) : Prop :=
  ∀ w ∈ t.V, t.rank v ≤ t.rank w → ∀ T ∈ prefixes t.F w, ¬T ⊆ S →
    EmptyAt T ((r.table w T).map Prod.snd) y

variable {t} {v : BandSet} {S : Scope} {z : ℕ} {a : ℕ → Arm}
    {b : Digits} {r : Scene} {c e x y : Word} {f : BandSet → Word} {W : Finset Word}

theorem Focus.escape (point : t.Focus r.wire v S z a b)
    (ht : t.Sound) (ad : t.Admissible r) (hv : v ∈ t.V) (hs : S ∈ prefixes t.F v)
    (extras : t.ExtraOK r.wire v c e)
    (target : x ∈ box S (t.domain r.wire v c a b)) :
    ∃ y, t.Letters y ∧ t.ExtraOK r.wire v c y ∧ Match (t.E v) y e ∧ Match S y x ∧
      t.Follows r.wire v c a b y ∧ t.Guard r v S y := by
  let X := t.leaves \ (S ∪ t.E v)
  let A := t.domain r.wire v c a b
  have wide (p : ℕ) (hp : p ∈ X) : p ≤ 8*t.J*(A p).card :=
    point.wide ht ad.wire hv hs c (mem_sdiff.mp hp).1
      (fun h => (mem_sdiff.mp hp).2 (mem_union_left _ h))
  obtain ⟨u,hu,avoid⟩ := ht.avoid ad.terms (H:=S) (Or.inr ⟨v,hv,hs⟩)
    (show X ⊆ t.leaves from sdiff_subset) wide
  let y := overlay (t.E v) e (overlay S x u)
  have ex : Match (t.E v) y e := overlay_on _ _ _
  have tx : Match S y x := by
    intro p hp
    have d := disjoint_right.mp (ht.ordered v hv v hv le_rfl) (pref_sub hs hp)
    simp [y,overlay,hp,d]
  have ok : Match X y u := by
    intro p hp
    have h : p ∉ S ∧ p ∉ t.E v := by
      simpa only [mem_union,not_or] using (mem_sdiff.mp hp).2
    simp [y,overlay,h.1,h.2]
  have lit : t.Letters y := by
    intro p hp
    by_cases m : p ∈ t.E v
    · rw [ex p m]
      exact openAt_lt (extras _ m)
    by_cases n : p ∈ S
    · rw [tx p n]
      exact domain_lt (box_on target p n)
    by_cases k : p ∈ X
    · rw [ok p k]
      exact domain_lt (box_on hu p k)
    simpa [y,overlay,m,n,box_off hu p k] using (lt_of_lt_of_le (by decide : (default : ℕ) < 2)
      (ht.prime_size p hp))
  refine ⟨y,lit,?_,ex,tx,?_,?_⟩
  · intro p hp
    rw [ex p hp]
    exact extras _ hp
  · intro p hp he
    by_cases m : p ∈ S
    · rw [tx p m]
      exact box_on target p m
    have k : p ∈ X := mem_sdiff.mpr ⟨hp,fun z => (mem_union.mp z).elim m he⟩
    rw [ok p k]
    exact box_on hu p k
  intro w hw rank T hT nsub
  have ne : (T \ S).Nonempty := by
    obtain ⟨p,hp,hn⟩ := Finset.not_subset.mp nsub
    exact ⟨p,mem_sdiff.mpr ⟨hp,hn⟩⟩
  have sub : T \ S ⊆ X := by
    intro p hp
    obtain ⟨m,n⟩ := mem_sdiff.mp hp
    have d := disjoint_right.mp (ht.ordered v hv w hw rank) (pref_sub hT m)
    exact mem_sdiff.mpr ⟨pref_leaves hw hT m,fun h => (mem_union.mp h).elim n d⟩
  intro row m eq
  exact avoid w hw T hT ne sub row m
    (match_trans (match_symm (match_mono sub ok)) (match_mono sdiff_subset eq))

theorem Stage.triangle (h : t.Stage r W f) (prev : t.Earlier r f v) (hv : v ∈ t.V)
    (hs : S ∈ prefixes t.F v) (guard : t.Guard r v S y) (hit : t.Outcome r (f v) y) :
    ∃ u ∈ r.table v S, t.Aligned (f v) y v u ∧ Match S y u.2 := by
  obtain ⟨w,hw,T,hT,u,hu,al,eq⟩ := hit
  have rank : t.rank v ≤ t.rank w := by
    by_contra! e
    have read := (h.ad.supports h.ok hw hT hu).2.2
    have same := h.sites.separate _ (h.sites.mem v hv) _ (h.sites.mem w hw) _ read
      (match_trans al.1 (match_symm (prev w hw e T hT u hu)))
    have := h.sites.distinct hv hw same
    exact (ne_of_lt e) (congrArg t.rank this.symm)
  have sub : T ⊆ S := by
    by_contra n
    exact guard w hw rank T hT n u.2 (Multiset.mem_map.mpr ⟨u,hu,rfl⟩) eq
  obtain ⟨rfl,rfl⟩ := h.ok.anti v hv w hw S hs T hT sub
  exact ⟨u,hu,al,eq⟩

theorem Stage.target (h : t.Stage r W f) (prev : t.Earlier r f v) (hv : v ∈ t.V)
    (hs : S ∈ prefixes t.F v) (gate : z ∈ t.door r.gates v (f v))
    (ctrl : t.DirectOK r.wire v z c) (extras : t.ExtraOK r.wire v c e)
    (point : t.Focus r.wire v S z a b) (target : x ∈ box S (t.domain r.wire v c a b)) :
    ∃ u ∈ r.table v S, t.Aligned (f v) e v u ∧ Match S x u.2 := by
  obtain ⟨y,ly,ey,my,xy,follow,guard⟩ := point.escape h.ok h.ad hv hs extras target
  have hit := point.strike h.ok h.ad h.cov h.sig h.sites hv hs gate ctrl ly ey follow
  obtain ⟨u,hu,⟨ma,ea⟩,sm⟩ := h.triangle prev hv hs guard hit
  exact ⟨u,hu,⟨ma,match_trans (match_symm (match_mono inter_subset_right my)) ea⟩,
    match_trans (match_symm xy) sm⟩

end
end Erdos1189.Dense.Dc.Data
