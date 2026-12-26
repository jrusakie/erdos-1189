import Erdos1189.Volumes
import Erdos1189.Tuning

/-! No exceptional intervals between successive constructions. -/
namespace Erdos1189.Supply
open Finset Box Box.Group
open scoped Classical
noncomputable section

variable {n k : ℕ} {J I K L : Type}
  [Fintype J] [Fintype I] [Fintype K] [Fintype L]

namespace Layout
variable (F : Layout n J I K L)

def fixed := (Low.base (n^39)).card + (F.west 0).base + (F.east 0).base +
  F.extra true + F.extra false - 3

theorem fixed_small (hn : Rich n) : F.fixed ≤ n^151 := by
  have sub : Low.base (n^39) ⊆ Icc 1 (n^39*n^39) := fun m hm =>
    mem_Icc.mpr ⟨le_of_lt (Low.bounds hm).1,(Low.bounds hm).2⟩
  have lb : (Low.base (n^39)).card ≤ n^150 := by
    refine (card_le_card sub).trans ?_
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact hn.mul le_rfl le_rfl (by decide)
  have := (F.west_dim hn 0).base_bound hn
  have := (F.east_dim hn 0).base_bound hn
  have := (F.ext_span.le true).2.trans (hn.pow (by decide : 52 ≤ 150))
  have := (F.ext_span.le false).2.trans (hn.pow (by decide : 52 ≤ 150))
  have := hn.absorb ((by decide : 11 ≤ 9600).trans hn.large) (by decide : 150 < 151)
  unfold fixed
  omega

variable [DecidableEq J] [DecidableEq I] [DecidableEq K] [DecidableEq L]
  [Nonempty J] [Nonempty I] [Nonempty K] [Nonempty L]

include F in
theorem make (hn : Rich n) (low : n^199 ≤ k) (high : 40000^2*k ≤ n^200) :
    ∃ S, IsIrreducibleCoveringSet S ∧ S.card = k ∧ Low.base (n^39) ⊆ S ∧
      ∀ m ∈ S, m ≤ 9600 * n^200 := by
  obtain ⟨x,y,δ,hx,hy,hδ,hk⟩ := tune hn low high (F.fixed_small hn)
  obtain ⟨d,hd,sd⟩ := adjust_weights hn F.a (by decide) hx
  obtain ⟨e,he,se⟩ := adjust_weights hn F.b (by decide) hy
  have a : Sized (F.west d) n := ⟨F.west_dim hn d,fun i => (hd i).1,fun i => (hd i).2⟩
  have b : Sized (F.east e) n := ⟨F.east_dim hn e,fun i => (he i).1,fun i => (he i).2⟩
  have co := compatible a b hn
  have p2 : 2 ≤ F.extra true := (F.ext_span.prime _).two_le
  have ql := hδ.trans (F.ext_span.le false).1
  have cp : Critical (F.final d e δ) := adjusted_critical co p2 ql
  have each (r) := adjusted_cost a b hn
    (F.ext_span.le true).2 (F.ext_span.le false).2 ql r
  have fit : Fits (F.final d e δ) n :=
    ⟨adjusted_separated ..,F.distinct hn d e δ,fun r => (each r).1,
      fun r => (each r).2,reads_all a hn _⟩
  obtain ⟨S,si,sc,sub,sb⟩ := transfer hn fit cp
  refine ⟨S,si,?_,sub,sb⟩
  have cg := adjusted_total (x:=x) (y:=y) co p2 ql sd se
  have aw : (F.west d).base = (F.west 0).base := rfl
  have ae : (F.east e).base = (F.east 0).base := rfl
  rw [aw,ae] at cg
  have q2 := (F.ext_span.prime false).two_le
  unfold fixed at hk
  unfold final at sc
  omega

end Layout

theorem finite_construction (hn : Rich n) (low : n^199 ≤ k) (high : 40000^2*k ≤ n^200) :
    ∃ S, IsIrreducibleCoveringSet S ∧ S.card = k ∧ Low.base (n^39) ⊆ S ∧
      ∀ m ∈ S, m ≤ 9600 * n^200 := by
  obtain ⟨b,c,hb,hc,⟨F⟩⟩ := layout hn
  let _ : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  let _ : Nonempty (Fin c) := ⟨⟨0,hc⟩⟩
  let _ : Nonempty (Fin (n^39)) := ⟨⟨0,pow_pos hn.positive _⟩⟩
  exact F.make hn low high

end
end Erdos1189.Supply
