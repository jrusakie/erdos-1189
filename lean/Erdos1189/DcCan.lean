import Erdos1189.DcShared

/-! Pair each terminal copy with one required tuple. Terminal copies need
not have the same support or the same projections on markers and extras. -/
namespace Erdos1189.Dense.Dc.Data
open Finset
open scoped Classical
noncomputable section

variable (t : Data)

def TerminalGoal (v : BandSet) (S : Scope) (w x : Word) : Prop :=
  Match t.M x w → (∀ p ∈ t.E v, x p = 0) → (∀ p ∈ S, x p < t.d v p) → False

def inscribe (S : Scope) (w y : Word) := overlay S y (overlay t.M w 0)

variable {t} {v : BandSet} {S : Scope}

theorem Sound.terminal_can (h : t.Sound) (hv : v ∈ t.V) (hs : S ∈ prefixes t.F v)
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

theorem Sound.terminals_can (h : t.Sound) (f : BandSet → Word) :
    Forces t.terminals (fun x => ∀ v ∈ t.V, ∀ S ∈ prefixes t.F v,
      t.TerminalGoal v S (f v) x) := by
  refine Forces.sum (C:=fun v x => ∀ S ∈ prefixes t.F v, t.TerminalGoal v S (f v) x) ?_
  intro v hv
  exact Forces.sum (C:=fun S => t.TerminalGoal v S (f v)) fun S hs => h.terminal_can hv hs _

theorem Sound.can (h : t.Sound) : Can t.plan := by
  obtain ⟨f,hm⟩ := h.marker_plan
  have eq : t.plan = t.circuits + t.markerOnly + t.gates + t.wireStock + t.terminals := by
    simp only [plan,wireStock,add_assoc]
  rw [eq]
  apply Forces.can
  refine ((hm.both h.wire_can).both (h.terminals_can f)).imp ?_
  rintro x _ ⟨⟨⟨v,hv,m,z⟩,ctrl⟩,last⟩
  obtain ⟨e,S,hs,low⟩ := ctrl v hv z
  exact last v hv S hs m e low

end
end Erdos1189.Dense.Dc.Data
