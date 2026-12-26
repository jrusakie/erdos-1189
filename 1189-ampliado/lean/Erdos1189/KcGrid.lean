import Erdos1189.KcBook

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

open Dc.Data

def atGate (a : Selector) (h : ℕ) (g : ℕ → Word) (y : Word) (i : ℕ) :=
  y a.H = h ∧ y a.q0 = g a.q0 i

def atTerm (t : Dc.Data) (g : ℕ → Word) (u : Scope × Word) (i : ℕ) :=
  Match (u.1 ∩ t.M) (fun q => g q i) u.2

structure Grid (t : Dc.Data) (a : Selector) (r : Core) (h : ℕ) (g : ℕ → Word) : Prop where
  inj : ∀ q ∈ t.M, Set.InjOn (g q) (range t.V.card)
  trace : ∀ i ∈ range t.V.card, Trace t r (fun y => atGate a h g y i) (fun q => g q i)

def scene (t : Dc.Data) (a : Selector) (r : Core) (b : Book) (h : ℕ) (g : ℕ → Word) : Scene where
  cycles := b.rows
  pure := b.pure
  gates v := (r.gates v).map fun y => stamp (copyData t) b (atGate a h g y) y
  wire := r.wire
  table := liftTable t r fun u => stamp (copyData t) b (atTerm t g u) u.2

variable {t : Dc.Data} {a : Selector} {r : Core} {b : Book} {h : ℕ} {g : ℕ → Word}
    {v : BandSet} {S : Scope} {u : Scope × Word}

theorem Budget.ad (pay : Budget t r) (ok : LegalBook (copyData t) b) :
    (copyData t).Admissible (scene t a r b h g) := by
  refine ⟨ok.circuits,ok.cost,?_,pay.lift_wire,pay.lift _⟩
  intro v hv
  simp only [scene,Multiset.card_map]
  exact pay.doors v hv

theorem Grid.virtual_cover (grid : Grid t a r h g) (ht : Sound t a) (pay : Budget t r)
    (ok : LegalBook (copyData t) b) : Covers ((copyData t).rows (scene t a r b h g)) := by
  intro x vx
  by_contra miss
  change Avoids ((copyData t).rows (scene t a r b h g)) x at miss
  obtain ⟨base,tab⟩ := avoid_add.mp miss
  obtain ⟨start,wire⟩ := avoid_add.mp base
  obtain ⟨other,gates⟩ := avoid_add.mp start
  obtain ⟨cycles,pure⟩ := avoid_add.mp other
  obtain ⟨i,hi,m⟩ := ok.read x vx cycles (avoid_paint.mp pure)
  rcases grid.trace i hi x vx wire with ⟨v,hv,y,hy,hit,eq⟩|⟨v,hv,S,hs,u,hu,hit,xu⟩
  · have uniqueness (j : ℕ) (hj : j ∈ range (copyData t).V.card) (e : atGate a h g y j) :
        j = i := grid.inj _ ht.base hj hi (e.2.symm.trans hit.2)
    have z := ok.encode hi m hit uniqueness y
    apply (avoid_paint.mp (avoid_sum.mp gates v hv)) _ (Multiset.mem_map.mpr ⟨y,hy,rfl⟩)
    intro p hp
    rcases mem_insert.mp hp with rfl|a
    · have off : t.G v ∉ (copyData t).M := fun a =>
        (higher t a).2 (mem_union_right _ (key_mem_old t (.gate v) hv))
      exact eq.trans (stamp_off off _ _ _).symm
    exact z p a
  obtain ⟨q,hq⟩ := (ht.reads _ hv _ hs _ (pay.row hv hs hu)).2.2
  have uniqueness (j : ℕ) (hj : j ∈ range (copyData t).V.card) (e : atTerm t g u j) :
      j = i := grid.inj q (mem_inter.mp hq).2 hj hi ((e q hq).trans (hit q hq).symm)
  have z := ok.encode hi m (P:=atTerm t g u) hit uniqueness u.2
  apply (avoid_sum.mp (avoid_sum.mp tab v hv) S hs)
  let f := fun u => stamp (copyData t) b (atTerm t g u) u.2
  refine ⟨liftRow t f u,Multiset.mem_map.mpr ⟨u,hu,rfl⟩,?_⟩
  intro p hp
  rcases mem_union.mp hp with left|right
  · have off : p ∉ (copyData t).M := fun e => (higher t e).2
      (mem_union_left _ (ht.outside hv hs (pay.row hv hs hu) left))
    exact (xu p left).trans (stamp_off off _ _ _).symm
  exact z p right

theorem Grid.stage (grid : Grid t a r h g) (ht : Sound t a) (pay : Budget t r)
    (ok : LegalBook (copyData t) b) :
    ∃ W f, (copyData t).Stage (scene t a r b h g) W f := by
  have ad := pay.ad (a:=a) (h:=h) (g:=g) ok
  have cover := grid.virtual_cover ht pay ok
  obtain ⟨W,sig⟩ := ht.copy.signals ad.circuits
  obtain ⟨_,_,f,sites⟩ := sig.capture ad.gates ad.pure ht.copy.ample
    (fun _ hw p => ht.copy.occupied ad cover sig hw p)
  exact ⟨W,f,ht.copy,ad,cover,sig,sites⟩

end
end Erdos1189.Dense.Kc
