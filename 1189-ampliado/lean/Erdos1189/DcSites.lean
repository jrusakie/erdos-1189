import Erdos1189.DcSignals

/-! Counting marker words, including arbitrary positions of gate rows. -/
namespace Erdos1189.Dense.Dc
open Finset
open scoped Classical
noncomputable section

theorem split_blocks {α : Type} {s : Finset α} {S : α → Scope} {d : α → ℕ}
    {R : Loaded} (h : FitsIn (∑ i ∈ s, block (S i) (d i)) R) :
    ∃ L : α → Ink, (∑ i ∈ s, paint (S i) (L i)) = R ∧
       ∀ i ∈ s, (L i).card ≤ d i := by
  obtain ⟨r,rfl,hr⟩ := split_sum h
  choose! L he hc using fun i (hi : i ∈ s) => split_block (hr i hi)
  exact ⟨L,sum_congr rfl he,hc⟩

namespace Data
variable (t : Data)

def door (g : BandSet → Ink) (v : BandSet) (w : Word) : Scope :=
  spare (t.G v) ((g v).filter (Match t.M w))

def Tight (g : BandSet → Ink) (v : BandSet) (w : Word) :=
  2 * (t.door g v w).card < t.G v

def GatePaid (g : BandSet → Ink) := ∀ v ∈ t.V, (g v).card ≤ t.G v - 1
def doorRows (g : BandSet → Ink) : Loaded :=
  ∑ v ∈ t.V, paint (insert (t.G v) t.M) (g v)

structure Sites (L : Ink) (g : BandSet → Ink) (W : Finset Word)
    (w : BandSet → Word) : Prop where
  mem : ∀ v ∈ t.V, w v ∈ W
  clear : ∀ v ∈ t.V, EmptyAt t.M L (w v)
  distinct : Set.InjOn w t.V
  off : ∀ v ∈ t.V, ∀ u ∈ t.V, u ≠ v → ¬t.Tight g u (w v)
  separate : ∀ w ∈ W, ∀ z ∈ W, ∀ S, Reads t.l t.f S → Match (S ∩ t.M) w z → w = z

variable {t} {R : Loaded} {L : Ink} {g : BandSet → Ink} {W : Finset Word}
    {v : BandSet} {x w z : Word}

theorem split_gates (h : FitsIn t.gates R) :
    ∃ g, t.doorRows g = R ∧ t.GatePaid g := split_blocks h

theorem Sound.gate_pos (h : t.Sound) (hv : v ∈ t.V) : 0 < t.G v :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (h.gate_space _ hv)

theorem door_size (g : BandSet → Ink) (v : BandSet) (w : Word) :
    t.G v ≤ (t.door g v w).card + (g v).card :=
  (spare_card _ _).trans (Nat.add_le_add_left (Multiset.card_le_card (Multiset.filter_le _ _)) _)

theorem Sound.door_open (h : t.Sound) (pay : t.GatePaid g) (hv : v ∈ t.V) (w : Word) :
    (t.door g v w).Nonempty := by
  have := pay _ hv
  have := h.gate_pos hv
  have := door_size (t:=t) g v w
  exact card_pos.mp (by omega)

theorem safe_gates (m : Match t.M x w)
    (d : ∀ v ∈ t.V, x (t.G v) ∈ t.door g v w) : Avoids (t.doorRows g) x := by
  refine avoid_sum.mpr fun v hv => avoid_paint.mpr ?_
  intro y hy k
  have am := match_trans (match_symm m) (match_mono (subset_insert _ _) k)
  exact (spare_mem.mp (d v hv)).2 y (Multiset.mem_filter.mpr ⟨hy,am⟩)
    (k _ (mem_insert_self ..)).symm

theorem Signals.unique_gate (h : t.Signals R W) (pay : t.GatePaid g)
    (hv : v ∈ t.V) (hw : w ∈ W) (hz : z ∈ W)
    (a : t.Tight g v w) (b : t.Tight g v z) : w = z := by
  by_contra ne
  have lim := filter_exclusive (g v) (Match t.M w) (Match t.M z)
    (fun _ q r => ne (h.inject _ hw _ hz (match_trans r (match_symm q))))
  have aa := spare_card (t.G v) ((g v).filter (Match t.M w))
  have bb := spare_card (t.G v) ((g v).filter (Match t.M z))
  have := pay _ hv
  unfold Tight door at a b
  omega

theorem Signals.capture (h : t.Signals R W) (pay : t.GatePaid g)
    (size : L.card ≤ 2^t.l - t.V.card) (room : t.V.card ≤ 2^t.l)
    (occupied : ∀ w ∈ W, EmptyAt t.M L w → ∃ v ∈ t.V, t.Tight g v w) :
    Full t.circuits R ∧ L.card = 2^t.l - t.V.card ∧ ∃ f, t.Sites L g W f := by
  let B := W.filter (EmptyAt t.M L)
  let A := W.filter (fun w => ¬EmptyAt t.M L w)
  have short : A.card ≤ L.card := by
    have row : ∀ w ∈ A, ∃ y ∈ L, Match t.M w y := by
      intro w hw
      simpa [EmptyAt] using (mem_filter.mp hw).2
    choose! r mr er using row
    have : A.card ≤ L.toFinset.card := by
      apply card_le_card_of_injOn r (fun w hw => Multiset.mem_toFinset.mpr (mr w hw))
      intro w hw z hz e
      apply h.inject w (mem_filter.mp hw).1 z (mem_filter.mp hz).1
      have m := er w hw
      rw [e] at m
      exact match_trans m (match_symm (er z hz))
    exact this.trans (Multiset.toFinset_card_le _)
  have tight : ∀ w ∈ B, ∃ v ∈ t.V, t.Tight g v w :=
    fun w hw => occupied w (mem_filter.mp hw).1 (mem_filter.mp hw).2
  choose! owner ov ot using tight
  have inj : Set.InjOn owner B := by
    intro w hw z hz e
    have a := ot w hw
    rw [e] at a
    exact h.unique_gate pay (ov z hz) (mem_filter.mp hw).1 (mem_filter.mp hz).1 a (ot z hz)
  have sub : B.image owner ⊆ t.V := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact ov _ hw
  have eq := card_image_of_injOn inj
  have div : B.card + A.card = W.card := card_filter_add_card_filter_not ..
  have many := h.many
  have small := card_le_card sub
  obtain ⟨full,sep⟩ := h.exactSize (by omega)
  have allv : B.image owner = t.V := eq_of_subset_of_card_le sub (by omega)
  have pick : ∀ v ∈ t.V, ∃ w ∈ B, owner w = v :=
    fun v hv => mem_image.mp (show v ∈ B.image owner by rwa [allv])
  choose! f mf ofv using pick
  have fm (v : BandSet) (hv : v ∈ t.V) := (mem_filter.mp (mf v hv)).1
  refine ⟨full,by omega,f,fm,fun v hv => (mem_filter.mp (mf v hv)).2,?_,?_,sep⟩
  · intro v hv u hu e
    exact (ofv v hv).symm.trans ((congrArg owner e).trans (ofv u hu))
  intro v hv u hu ne a
  have b := ot _ (mf u hu)
  rw [ofv _ hu] at b
  have e := h.unique_gate pay hu (fm v hv) (fm u hu) a b
  exact ne ((ofv u hu).symm.trans ((congrArg owner e.symm).trans (ofv v hv)))

end Data
end
end Erdos1189.Dense.Dc
