import Erdos1189.KcVirtual

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

open Dc.Data

structure Core where
  gates : BandSet → Ink
  wire : Wire
  table : Table

structure Budget (t : Dc.Data) (r : Core) : Prop where
  doors : t.GatePaid r.gates
  wire : t.WirePaid r.wire
  terms : t.Paid r.table

/-- After setting the new coordinates, only these two kinds of hits remain. -/
def Trace (t : Dc.Data) (r : Core) (P : Word → Prop) (w : Word) : Prop :=
  ∀ x : Word, Valid x → Avoids (t.wireRows r.wire) x →
   (∃ v ∈ t.V, ∃ y ∈ r.gates v, P y ∧ x (t.G v) = y (t.G v)) ∨
   ∃ v ∈ t.V, ∃ S ∈ prefixes t.F v, ∃ u ∈ r.table v S,
     Match (u.1 ∩ t.M) w u.2 ∧ Match (u.1 \ t.M) x u.2

def liftRow (t : Dc.Data) (f : Scope × Word → Word) (u : Scope × Word) :=
  (rename t u.1, f u)

def liftTable (t : Dc.Data) (r : Core) (f : Scope × Word → Word) : Table :=
  fun v S => (r.table v S).map (liftRow t f)

variable {t : Dc.Data} {a : Selector} {r : Core} {P : Word → Prop} {w : Word}
    {v : BandSet} {S : Scope} {u : Scope × Word}

theorem Budget.row (ad : Budget t r) (hv : v ∈ t.V) (hs : S ∈ prefixes t.F v)
    (hu : u ∈ r.table v S) : u.1 ∈ t.U v S :=
  Multiset.mem_of_le (ad.terms _ hv _ hs) (Multiset.mem_map.mpr ⟨u,hu,rfl⟩)

theorem Budget.lift (ad : Budget t r) (f : Scope × Word → Word) :
    (copyData t).Paid (liftTable t r f) := by
  intro v hv S hs
  have pm : (r.table v S).map Prod.fst ≤ t.U v S := ad.terms _ hv _ hs
  have h := Multiset.map_le_map (f:=rename t) pm
  rw [Multiset.map_map] at h
  unfold FitsIn liftTable
  rw [Multiset.map_map]
  exact h

theorem Budget.lift_wire (ad : Budget t r) : (copyData t).WirePaid r.wire := by
  refine ⟨?_,ad.wire.common⟩
  intro v hv
  have own := ad.wire.own v hv
  refine ⟨?_,own.digit,own.feed,own.trim⟩
  intro i hi
  have sm := own.small i hi
  exact ⟨sm.start,sm.latch,sm.tip⟩

theorem Trace.has_gate (tr : Trace t r P w) (h : Sound t a) (pay : Budget t r) :
    ∃ v ∈ t.V, ∃ y ∈ r.gates v, P y := by
  let d := copyData t
  let r' : Scene := ⟨0,0,fun _ => 0,r.wire,liftTable t r Prod.snd⟩
  have ad : d.Admissible r' := by
    refine ⟨?_,?_,?_,pay.lift_wire,pay.lift _⟩
    · simp [r',FitsIn]
    · simp [r']
    · intro v hv; simp [r']
  have ok : d.Sound := h.copy
  have quiet (v : BandSet) (hv : v ∈ d.V) : ¬d.Tight r'.gates v 0 := by
    have := Dc.Data.door_size (t:=d) r'.gates v 0
    simp only [r',Multiset.card_zero] at this ⊢
    unfold Dc.Data.Tight
    omega
  choose! q hq using fun v (hv : v ∈ d.V) => ok.off hv (ad.wire.own v hv) (quiet v hv)
  obtain ⟨b,y,hb,hy,c,fail⟩ := ok.neutral ad
  have on (p : ℕ) (hp : p ∈ d.M) : (0 : Word) p < p := by
    have := ok.marker_size p hp
    simpa using (by omega : 0 < p)
  obtain ⟨x,vx,_,xy,_,safe⟩ := ok.attach (q:=q) on hb hy c fun v hv => hq _ hv b hb y hy
  rcases tr x vx safe with ⟨v,hv,m,hm,p,_⟩|⟨v,hv,S,hs,u,hu,_,mx⟩
  · exact ⟨v,hv,m,hm,p⟩
  have sp (p : ℕ) (hp : p ∈ t.primes) (m : p ∈ u.1) : y p = u.2 p :=
    (xy p hp).symm.trans (mx _ (mem_sdiff.mpr ⟨m,disjoint_right.mp h.apart hp⟩))
  refine False.elim (fail u.2 ⟨v,hv,S,hs,liftRow t Prod.snd u,
    Multiset.mem_map.mpr ⟨u,hu,rfl⟩,⟨match_refl _ _,?_⟩,?_⟩)
  · intro p hp
    obtain ⟨m,e⟩ := mem_inter.mp hp
    have ep := extra_prime (t:=t) hv e
    refine sp p ep ?_
    exact (mem_sdiff.mp ((mem_union.mp m).resolve_right (fun k =>
      (higher t k).2 (mem_union_left _ ep)))).1
  intro p hp
  exact sp p (prime_mem (pref_leaves hv hs hp)) ((h.reads _ hv _ hs _ (pay.row hv hs hu)).1 hp)

end
end Erdos1189.Dense.Kc
