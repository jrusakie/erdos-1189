import Erdos1189.KcTrace
import Erdos1189.KcForced

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

open Dc.Data

structure TrialInk where
  reg : Ink
  marker : Ink
  test : Ink
  deriving Inhabited

structure Script where
  unary : Ink
  hub : Ink
  check : ℕ → Ink
  forbid : ℕ → Ink
  share : ℕ → ℕ → Ink
  trial : ℕ → TrialInk
  zmain : Ink
  marker : ℕ → Ink
  core : Core

namespace Script

variable (m : Script) (t : Dc.Data) (a : Selector)

def switches : Loaded :=
  paint {a.L} m.unary + paint {a.L,a.H} m.hub +
    ∑ q ∈ t.M, paint {a.L,a.Hq q} (m.check q)

def registers : Loaded :=
  ∑ i ∈ range t.V.card, (paint {a.Z,a.U i} (m.forbid i) +
    ∑ q ∈ t.M, paint {a.U i,q} (m.share i q))

def tests : Loaded :=
  ∑ q ∈ t.M, (paint {a.Hq q,a.Z} (m.trial q).reg +
    paint {a.Hq q,q} (m.trial q).marker +
    paint {a.Hq q,a.Z,q} (m.trial q).test)

def main : Loaded :=
  paint {a.H,a.Z} m.zmain + ∑ q ∈ t.M, paint {a.H,q} (m.marker q)

def gates : Loaded :=
  ∑ v ∈ t.V, paint {a.H,a.q0,t.G v} (m.core.gates v)

def rows : Loaded :=
  m.switches t a + m.registers t a + m.tests t a + m.main t a +
    m.gates t a + t.wireRows m.core.wire +
    ∑ v ∈ t.V, ∑ S ∈ prefixes t.F v, m.core.table v S

end Script

structure Checks (t : Dc.Data) (a : Selector) (m : Script) : Prop where
  unary : m.unary.card ≤ a.L - (t.M.card + 1)
  hub : m.hub.card ≤ a.H - 1
  check : ∀ q ∈ t.M, (m.check q).card ≤ a.Hq q - 1
  forbid : ∀ i ∈ range t.V.card, (m.forbid i).card ≤ t.V.card - 1
  share : ∀ i ∈ range t.V.card, ∀ q ∈ t.M, (m.share i q).card ≤ a.U i - 1
  reg : ∀ q ∈ t.M, (m.trial q).reg.card ≤ a.Z - t.V.card
  marker : ∀ q ∈ t.M, (m.trial q).marker.card ≤ q - t.V.card
  test : ∀ q ∈ t.M, (m.trial q).test.card ≤ t.V.card
  zmain : m.zmain.card ≤ a.Z - t.V.card
  main : ∀ q ∈ t.M, (m.marker q).card ≤ q - t.V.card
  core : Budget t m.core

variable {t : Dc.Data} {a : Selector} {R : Loaded}

theorem layout (t : Dc.Data) (a : Selector) :
    a.plan t = a.switches t + a.registers t + (∑ q ∈ t.M, a.trial t q) +
    a.main t + a.gates t + t.wireStock + t.terminals := by
  simp only [Selector.plan,Selector.stock,wireStock,add_assoc]

theorem parse_trial {q : ℕ} (h : FitsIn (a.trial t q) R) :
    ∃ m : TrialInk, paint {a.Hq q,a.Z} m.reg + paint {a.Hq q,q} m.marker +
       paint {a.Hq q,a.Z,q} m.test = R ∧ m.reg.card ≤ a.Z - t.V.card ∧
       m.marker.card ≤ q - t.V.card ∧ m.test.card ≤ t.V.card := by
  obtain ⟨A,B,rfl,ha,hb⟩ := split_add h
  obtain ⟨C,D,rfl,hc,hd⟩ := split_add ha
  obtain ⟨u,rfl,hu⟩ := split_block hc
  obtain ⟨v,rfl,hv⟩ := split_block hd
  obtain ⟨w,rfl,hw⟩ := split_block hb
  exact ⟨⟨u,v,w⟩,rfl,hu,hv,hw⟩

theorem parse (h : FitsIn (a.plan t) R) :
    ∃ m : Script, m.rows t a = R ∧ Checks t a m := by
  rw [layout] at h
  obtain ⟨A1,B1,rfl,ha1,hb1⟩ := split_add h
  obtain ⟨tb,rfl,htb⟩ := split_table hb1
  obtain ⟨A2,B2,rfl,ha2,hb2⟩ := split_add ha1
  obtain ⟨wire,rfl,hw⟩ := split_wire hb2
  obtain ⟨A3,B3,rfl,ha3,hb3⟩ := split_add ha2
  obtain ⟨g,rfl,hg⟩ := split_blocks hb3
  obtain ⟨A4,B4,rfl,ha4,hb4⟩ := split_add ha3
  obtain ⟨C,D,rfl,hc,hd⟩ := split_add hb4
  obtain ⟨z,rfl,hz⟩ := split_block hc
  obtain ⟨main,rfl,hm⟩ := split_blocks hd
  obtain ⟨A5,B5,rfl,ha5,hb5⟩ := split_add ha4
  obtain ⟨k,rfl,hk⟩ := split_sum hb5
  choose! ts et treg tm tt using fun q hq => parse_trial (hk q hq)
  rw [←sum_congr rfl et]
  obtain ⟨A6,B6,rfl,ha6,hb6⟩ := split_add ha5
  obtain ⟨b,rfl,hreg⟩ := split_sum hb6
  have item (i : ℕ) (hi : i ∈ range t.V.card) :
      ∃ f : Ink, ∃ s : ℕ → Ink,
        paint {a.Z,a.U i} f + (∑ q ∈ t.M, paint {a.U i,q} (s q)) = b i ∧
        f.card ≤ t.V.card - 1 ∧ ∀ q ∈ t.M, (s q).card ≤ a.U i - 1 := by
    obtain ⟨C,D,e,hc,hd⟩ := split_add (hreg i hi)
    obtain ⟨f,rfl,hf⟩ := split_block hc
    obtain ⟨s,rfl,hs⟩ := split_blocks hd
    exact ⟨f,s,e,hf,hs⟩
  choose! f s er hf hs using item
  rw [←sum_congr rfl er]
  obtain ⟨C,D,rfl,hc,hd⟩ := split_add ha6
  obtain ⟨k,rfl,hk⟩ := split_blocks hd
  obtain ⟨A7,B7,rfl,ha7,hb7⟩ := split_add hc
  obtain ⟨u,rfl,hu⟩ := split_block ha7
  obtain ⟨y,rfl,hy⟩ := split_block hb7
  exact ⟨⟨u,y,k,f,s,ts,z,main,⟨g,wire,tb⟩⟩,rfl,
    hu,hy,hk,hf,hs,treg,tm,tt,hz,hm,hg,hw,htb⟩

end
end Erdos1189.Dense.Kc
