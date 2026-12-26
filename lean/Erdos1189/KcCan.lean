import Erdos1189.KcPositive

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

open Dc.Data

variable {t : Dc.Data} {a : Selector} {v : BandSet} {S : Scope}

theorem Sound.gate_mark (ht : Sound t a) (hv : v ∈ t.V) (i : ℕ) :
    Forces (block {a.H,a.q0,t.G v} (t.G v - 1))
      (fun x => x a.H = 0 → x a.q0 = i → x (t.G v) = 0) := by
  let y (j p : ℕ) := if p = a.H then 0 else if p = a.q0 then i else j
  have n0 : a.H ≠ a.q0 := ht.fresh .main trivial ht.base
  have n1 : a.H ≠ t.G v := ht.key_apart .main trivial (.gate v) hv
  have n2 : t.G v ≠ a.q0 := fun e => ht.aux_free (.gate v) hv
    (mem_union_left _ (show t.G v ∈ t.M from e.symm ▸ ht.base))
  refine (cover_points _ (Ico 1 (t.G v)) y (n:=t.G v-1) (by simp)).imp ?_
  intro x vx av main bit
  by_contra ne
  exact av (x (t.G v)) (mem_Ico.mpr ⟨by omega,vx _ (ht.copy.gate_pos hv)⟩)
    (match_triple.mpr ⟨by simp [y,main],by simp [y,n0.symm,bit],by simp [y,n1.symm,n2]⟩)

theorem Sound.selected (ht : Sound t a) :
    ∃ f : BandSet → Word, Forces (a.stock t)
      (fun x => ∃ v ∈ t.V, Match t.M x (f v) ∧ x (t.G v) = 0) := by
  obtain ⟨index,_,all⟩ := pair_surj t.V (range t.V.card) (card_range _).symm
  have door : Forces (a.gates t)
      (fun x => ∀ v ∈ t.V, x a.H = 0 → x a.q0 = index v → x (t.G v) = 0) :=
    Forces.sum (C:=fun v x => x a.H = 0 → x a.q0 = index v → x (t.G v) = 0)
      fun v hv => ht.gate_mark hv _
  have first := ((ht.choose_gate.both ht.positive_shared).both ht.positive_tests).both ht.positive_main
  refine ⟨fun v _ => index v,(first.both door).imp ?_⟩
  rintro x _ ⟨⟨⟨⟨either,same⟩,test⟩,main⟩,gates⟩
  have on : x a.H = 0 := either.resolve_right (fun ⟨q,hq,e⟩ => test same q hq e)
  obtain ⟨z,ms⟩ := main on
  obtain ⟨v,hv,eq⟩ := all (x a.Z) (mem_range.mpr z)
  have link (q : ℕ) (hq : q ∈ t.M) : x q = index v := (same z q hq (ms q hq)).trans eq.symm
  exact ⟨v,hv,link,gates v hv on (link _ ht.base)⟩

/-- Here only the scope inclusion from the original terminal construction
is required. The terminals can read any nonempty set of the markers. -/
theorem Sound.terminal_can (h : Sound t a) (hv : v ∈ t.V) (hs : S ∈ prefixes t.F v)
    (w : Word) : Forces (t.U v S) (t.TerminalGoal v S w) := by
  let Z := box S (fun p => range (t.d v p))
  have eq : (t.U v S).card = Z.val.card := by simpa [Z] using h.quota _ hv _ hs
  obtain ⟨R,first,second⟩ := multiset_zip (t.U v S) Z.val eq
  let load (u : Scope × Word) := (u.1,t.inscribe S w u.2)
  have pay : (R.map load).map Prod.fst = t.U v S := by
    rw [Multiset.map_map]
    exact first
  refine ⟨R.map load,pay.le,?_⟩
  intro x _ avoid mark extras low
  have inside : cutWord S x ∈ Z := cutWord_mem fun _ hp => mem_range.mpr (low _ hp)
  have assigned : cutWord S x ∈ R.map Prod.snd := by
    rw [second]
    exact inside
  obtain ⟨u,hu,letter⟩ := Multiset.mem_map.mp assigned
  have present : u.1 ∈ t.U v S := by
    rw [← first]
    exact Multiset.mem_map.mpr ⟨u,hu,rfl⟩
  have support := (h.reads _ hv _ hs _ present).2.1
  apply avoid
  refine ⟨load u,Multiset.mem_map.mpr ⟨u,hu,rfl⟩,?_⟩
  intro p hp
  change x p = t.inscribe S w u.2 p
  by_cases sp : p ∈ S
  · rw [inscribe,overlay_on S _ _ p sp,letter,cutWord_on S x p sp]
  by_cases mp : p ∈ t.M
  · simpa [inscribe,overlay,sp,mp] using mark p mp
  have ep : p ∈ t.E v := (mem_union.mp (support hp)).resolve_left
    (fun e => (mem_union.mp e).elim sp mp)
  simp [inscribe,overlay,sp,mp,extras p ep]

theorem Sound.terminals_can (h : Sound t a) (f : BandSet → Word) :
    Forces t.terminals (fun x => ∀ v ∈ t.V, ∀ S ∈ prefixes t.F v,
      t.TerminalGoal v S (f v) x) := by
  refine Forces.sum (C:=fun v x => ∀ S ∈ prefixes t.F v, t.TerminalGoal v S (f v) x) ?_
  intro v hv
  exact Forces.sum (C:=fun S => t.TerminalGoal v S (f v)) fun S hs => h.terminal_can hv hs _


theorem Sound.can (ht : Sound t a) : Can (a.plan t) := by
  obtain ⟨f,start⟩ := ht.selected
  have ctrl : Forces t.wireStock t.ControlGoal := ht.copy.wire_can
  have eq : a.plan t = a.stock t + t.wireStock + t.terminals := by
    simp only [Selector.plan,wireStock,add_assoc]
  rw [eq]
  apply Forces.can
  refine ((start.both ctrl).both (ht.terminals_can f)).imp ?_
  rintro x _ ⟨⟨⟨v,hv,m,z⟩,wire⟩,last⟩
  obtain ⟨e,S,hs,low⟩ := wire v hv z
  exact last v hv S hs m e low

end
end Erdos1189.Dense.Kc
