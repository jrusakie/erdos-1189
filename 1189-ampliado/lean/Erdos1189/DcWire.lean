import Erdos1189.DcSites
import Erdos1189.DcLoad

/-! Separating one marking into private and shared controls, without
assuming that any two copies have retained their intended letters. -/
namespace Erdos1189.Dense.Dc.Data
open Finset
open scoped Classical
noncomputable section

structure SmallInk where
  start : Ink
  latch : ℕ → Ink
  tip : ℕ → Ink
  deriving Inhabited

structure LocalInk where
  small : ℕ → SmallInk
  digit : ℕ → ℕ → Ink
  feed : ℕ → Ink
  trim : ℕ → Ink
  deriving Inhabited

structure Wire where
  own : BandSet → LocalInk
  common : ℕ → ℕ → ℕ → Ink

variable (t : Data)

def smRows (v : BandSet) (i : ℕ) (s : SmallInk) : Loaded :=
  paint {t.G v,t.A v i} s.start +
    ∑ p ∈ t.F i, (paint {t.A v i,t.cp v p} (s.latch p) +
                 paint {t.cp v p,p} (s.tip p))

def digRows (v : BandSet) (i : ℕ) (s : ℕ → Ink) : Loaded :=
  ∑ j ∈ range t.J, paint {t.G v,t.B i j} (s j)

def dirRows (v : BandSet) (s : LocalInk) : Loaded :=
  (∑ c ∈ t.direct v, paint {t.G v,c} (s.feed c)) +
  ∑ p ∈ t.reduced v, paint {t.C v p,p} (s.trim p)

def ownRows (v : BandSet) (s : LocalInk) : Loaded :=
  (∑ i ∈ t.small v, t.smRows v i (s.small i)) +
  (∑ i ∈ t.large v, t.digRows v i (s.digit i)) + t.dirRows v s

def hubRows (i : ℕ) (s : ℕ → ℕ → Ink) : Loaded :=
  ∑ p ∈ t.F i, ∑ j ∈ range t.J, paint {t.B i j,p} (s p j)

def wireStock : Stock :=
  (∑ v ∈ t.V, t.controls v) + (∑ i ∈ t.large t.bands, t.sharedStock i)

def wireRows (s : Wire) : Loaded :=
  (∑ v ∈ t.V, t.ownRows v (s.own v)) + (∑ i ∈ t.large t.bands, t.hubRows i (s.common i))

structure SmPaid (v : BandSet) (i : ℕ) (s : SmallInk) : Prop where
  start : s.start.card ≤ t.A v i - (t.F i).card
  latch : ∀ p ∈ t.F i, (s.latch p).card ≤ t.cp v p - 1
  tip : ∀ p ∈ t.F i, (s.tip p).card ≤ p - t.d v p

structure OwnPaid (v : BandSet) (s : LocalInk) : Prop where
  small : ∀ i ∈ t.small v, t.SmPaid v i (s.small i)
  digit : ∀ i ∈ t.large v, ∀ j < t.J, (s.digit i j).card ≤ t.B i j - t.m i
  feed : ∀ c ∈ t.direct v, (s.feed c).card ≤ c - 1
  trim : ∀ p ∈ t.reduced v, (s.trim p).card ≤ t.reduction v p

structure WirePaid (s : Wire) : Prop where
  own : ∀ v ∈ t.V, t.OwnPaid v (s.own v)
  common : ∀ i ∈ t.large t.bands, ∀ p ∈ t.F i, ∀ j < t.J,
      (s.common i p j).card ≤ t.digitQuota p j

variable {t} {R : Loaded} {i : ℕ} {v : BandSet}

theorem split_sm (h : FitsIn (t.smallStock v i) R) :
    ∃ s, t.smRows v i s = R ∧ t.SmPaid v i s := by
  obtain ⟨A,B,rfl,ha,hb⟩ := split_add h
  obtain ⟨a,rfl,ca⟩ := split_block ha
  obtain ⟨b,rfl,cb⟩ := split_sum hb
  have arm (p : ℕ) (hp : p ∈ t.F i) :
      ∃ c d : Ink, paint {t.A v i,t.cp v p} c + paint {t.cp v p,p} d = b p ∧
        c.card ≤ t.cp v p - 1 ∧ d.card ≤ p - t.d v p := by
    obtain ⟨C,D,e,hc,hd⟩ := split_add (cb p hp)
    obtain ⟨c,rfl,cc⟩ := split_block hc
    obtain ⟨d,rfl,cd⟩ := split_block hd
    exact ⟨c,d,e,cc,cd⟩
  choose! c d e hc hd using arm
  exact ⟨⟨a,c,d⟩,congrArg (paint _ a + ·) (sum_congr rfl e),ca,hc,hd⟩

theorem split_own (h : FitsIn (t.controls v) R) :
    ∃ s, t.ownRows v s = R ∧ t.OwnPaid v s := by
  obtain ⟨X,Y,rfl,hx,hy⟩ := split_add h
  obtain ⟨A,B,rfl,ha,hb⟩ := split_add hx
  obtain ⟨a,rfl,ca⟩ := split_sum ha
  choose! s e hs using fun i (hi : i ∈ t.small v) => split_sm (ca i hi)
  obtain ⟨b,rfl,cb⟩ := split_sum hb
  choose! d e' hd using fun i (hi : i ∈ t.large v) => split_blocks (cb i hi)
  obtain ⟨C,D,rfl,hc,hD⟩ := split_add hy
  obtain ⟨c,rfl,cc⟩ := split_blocks hc
  obtain ⟨u,rfl,cu⟩ := split_blocks hD
  refine ⟨⟨s,d,c,u⟩,?_,hs,fun i hi j hj => hd i hi j (mem_range.mpr hj),cc,cu⟩
  exact congrArg (· + _) (congrArg₂ (· + ·) (sum_congr rfl e) (sum_congr rfl e'))

theorem split_wire (h : FitsIn t.wireStock R) :
    ∃ s, t.wireRows s = R ∧ t.WirePaid s := by
  obtain ⟨X,Y,rfl,hx,hy⟩ := split_add h
  obtain ⟨a,rfl,ha⟩ := split_sum hx
  choose! q e hq using fun v (hv : v ∈ t.V) => split_own (ha v hv)
  obtain ⟨b,rfl,hb⟩ := split_sum hy
  have spoke (i : ℕ) (hi : i ∈ t.large t.bands) :
      ∃ s, t.hubRows i s = b i ∧ ∀ p ∈ t.F i, ∀ j < t.J, (s p j).card ≤ t.digitQuota p j := by
    obtain ⟨r,er,hr⟩ := split_sum (hb i hi)
    choose! f ef hf using fun p (hp : p ∈ t.F i) => split_blocks (hr p hp)
    exact ⟨f,(sum_congr rfl ef).trans er,fun p hp j hj => hf p hp j (mem_range.mpr hj)⟩
  choose! k ek hk using spoke
  exact ⟨⟨q,k⟩,congrArg₂ (· + ·) (sum_congr rfl e) (sum_congr rfl ek),hq,hk⟩

theorem split_table (h : FitsIn t.terminals R) :
    ∃ r : Table, (∑ v ∈ t.V, ∑ S ∈ prefixes t.F v, r v S) = R ∧ t.Paid r := by
  obtain ⟨a,rfl,ha⟩ := split_sum h
  choose! r e hr using fun v (hv : v ∈ t.V) => split_sum (ha v hv)
  exact ⟨r,sum_congr rfl e,hr⟩

end
end Erdos1189.Dense.Dc.Data
