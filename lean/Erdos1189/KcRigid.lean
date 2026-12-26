import Erdos1189.KcGrid

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

open Dc.Data

variable {d : Dc.Data} {b : Book} {t : Dc.Data} {a : Selector} {r : Core} {h : ℕ}
    {g : ℕ → Word} {v : BandSet} {W : Finset Word} {f : BandSet → Word} {r' : Scene}

theorem gate_rigid (st : d.Stage r' W f) (hv : v ∈ d.V) :
    (r'.gates v).card = d.G v - 1 ∧ r'.gates v ≠ 0 ∧
    ∀ y ∈ r'.gates v, Match d.M (f v) y := by
  obtain ⟨u,hu,l⟩ := st.ok.occupied st.ad st.cov st.sig (st.sites.mem v hv) (st.sites.clear v hv)
  have e : u = v := by_contra fun ne => st.sites.off v hv u hu ne l
  subst u
  let A := (r'.gates v).filter (Match d.M (f v))
  have small := st.gate_unique hv
  have lim : d.G v ≤ (d.door r'.gates v (f v)).card + A.card :=
    spare_card _ _
  have sub : A ≤ r'.gates v := Multiset.filter_le _ _
  have lt := Multiset.card_le_card sub
  have pay := st.ad.gates v hv
  unfold Tight at l
  have exactA : A = r'.gates v := Multiset.eq_of_le_of_card_le sub (by omega)
  refine ⟨by omega,?_,Multiset.filter_eq_self.mp exactA⟩
  intro z
  rw [z,Multiset.card_zero] at lt
  omega

theorem site_name (st : (copyData t).Stage (scene t a r b h g) W f)
    (ok : LegalBook (copyData t) b) (hv : v ∈ t.V) :
    ∃ i ∈ range t.V.card, Match (copyData t).M (f v) (b.name i) := by
  let x := overlay (copyData t).M (f v) 0
  have mx : Match (copyData t).M x (f v) := overlay_on _ _ _
  have mem := st.sites.mem v hv
  have vx : Valid x := by
    intro p hp
    by_cases q : p ∈ (copyData t).M
    · exact (mx p q).trans_lt (st.sig.validOn _ mem p q)
    simpa [x,overlay,q] using hp
  have pure : EmptyAt (copyData t).M b.pure x :=
    fun y hy eq => st.sites.clear v hv y hy (match_trans (match_symm mx) eq)
  obtain ⟨i,hi,mi⟩ := ok.read x vx (st.sig.avoids _ mem x mx) pure
  exact ⟨i,hi,match_trans (match_symm mx) mi⟩

structure Rigid (t : Dc.Data) (a : Selector) (r : Core) (h : ℕ) (g : ℕ → Word) : Prop where
  wire : Full t.wireStock (t.wireRows r.wire)
  terms : ∀ v ∈ t.V, ∀ S ∈ prefixes t.F v, Full (t.U v S) (r.table v S)
  gates : ∀ v ∈ t.V, (r.gates v).card = t.G v - 1
  assign : ∀ v ∈ t.V, ∃ i ∈ range t.V.card, r.gates v ≠ 0 ∧
    (∀ y ∈ r.gates v, atGate a h g y i) ∧
    ∀ S ∈ prefixes t.F v, ∀ u ∈ r.table v S, atTerm t g u i

theorem Grid.rigid (grid : Grid t a r h g) (ht : Sound t a) (pay : Budget t r) :
    Rigid t a r h g := by
  obtain ⟨b,ok⟩ := ht.book
  obtain ⟨W,f,st⟩ := grid.stage ht pay ok
  refine ⟨st.wire_full,?_,?_,?_⟩
  · intro v hv S hs
    have old := (st.fullLocked hv (st.induct v hv)).1 S hs
    have sz := Multiset.card_le_card old
    have physical : (r.table v S).map Prod.fst ≤ t.U v S := pay.terms v hv S hs
    refine (Multiset.eq_of_le_of_card_le physical ?_).ge
    simpa only [copyData,scene,liftTable,Multiset.card_map] using sz
  · intro v hv
    have e := (gate_rigid st hv).1
    simp only [scene,Multiset.card_map] at e
    exact e
  intro v hv
  obtain ⟨i,hi,m⟩ := site_name st ok hv
  have val := st.sig.validOn _ (st.sites.mem v hv)
  obtain ⟨_,ne,all⟩ := gate_rigid st hv
  refine ⟨i,hi,?_,?_,?_⟩
  · intro z
    apply ne
    simp [scene,z]
  · intro y hy
    refine ok.decode hi m val (y:=y) ?_
    exact all _ (Multiset.mem_map.mpr ⟨y,hy,rfl⟩)
  intro S hs u hu
  let conv := fun u => stamp (copyData t) b (atTerm t g u) u.2
  have z := (st.fullLocked hv (st.induct v hv)).2 S hs
    (liftRow t conv u) (Multiset.mem_map.mpr ⟨u,hu,rfl⟩)
  refine ok.decode hi m val (y:=u.2) ?_
  intro p hp
  exact z p (mem_inter.mpr ⟨mem_union_right _ hp,hp⟩)

end
end Erdos1189.Dense.Kc
