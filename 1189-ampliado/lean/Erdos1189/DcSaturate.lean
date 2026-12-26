import Erdos1189.DcTarget

/-! Equality for every choice, followed by strong induction on rank. -/
namespace Erdos1189.Dense.Dc.Data
open Finset
open scoped Classical
noncomputable section

variable (t : Data)

def Saturated (r : Scene) (f : BandSet → Word) (v : BandSet) : Prop :=
  ∀ z ∈ t.door r.gates v (f v), ∀ c, t.DirectOK r.wire v z c →
  ∀ e, t.ExtraOK r.wire v c e → ∀ S ∈ prefixes t.F v,
    Full (t.U v S) (r.table v S) ∧ (∀ u ∈ r.table v S, t.Aligned (f v) e v u) ∧
    t.PathFull r.wire v S z c

variable {t} {v : BandSet} {S : Scope} {z : ℕ} {r : Scene}
    {f : BandSet → Word} {W : Finset Word} {c : Word}

theorem Stage.saturate (h : t.Stage r W f) (prev : t.Earlier r f v) (hv : v ∈ t.V) :
    t.Saturated r f v := by
  intro z gate c ctrl e extra S hs
  obtain ⟨a,b,point⟩ := h.ok.focus h.ad.wire hv hs z
  let A := t.domain r.wire v c a b
  let L : Loaded := (r.table v S).filter (t.Aligned (f v) e v)
  have covers (x : Word) (hx : x ∈ box S A) : ∃ y ∈ L.map Prod.snd, Match S x y := by
    obtain ⟨u,hu,al,ma⟩ := h.target prev hv hs gate ctrl extra point hx
    exact ⟨u.2,Multiset.mem_map.mpr ⟨u,Multiset.mem_filter.mpr ⟨hu,al⟩,rfl⟩,ma⟩
  have cap := box_count_covered (Finset.Subset.refl _) covers
  rw [box_card,Multiset.card_map] at cap
  have low : ∀ p ∈ S, t.d v p ≤ (A p).card :=
    h.ok.domain_low h.ad.wire hv hs c a b
  have pos (p : ℕ) (hp : p ∈ S) : 0 < t.d v p := by
    obtain ⟨i,hi,m⟩ := mem_biUnion.mp (pref_sub hs hp)
    exact h.ok.positive v hv i hi p m
  have dl : (∏ p ∈ S, t.d v p) ≤ ∏ p ∈ S, (A p).card :=
    prod_le_prod₀ (fun _ _ => Nat.zero_le _) low
  have lsub : L ≤ r.table v S := Multiset.filter_le _ _
  have mid := Multiset.card_le_card lsub
  have paid := h.ad.terms v hv S hs
  have upper := Multiset.card_le_card paid
  rw [Multiset.card_map,h.ok.quota v hv S hs] at upper
  have all := Multiset.eq_of_le_of_card_le lsub (by omega)
  refine ⟨?_,Multiset.filter_eq_self.mp all,point.force h.ok h.ad.wire hv ?_⟩
  · apply le_of_eq
    symm
    apply Multiset.eq_of_le_of_card_le paid
    rw [Multiset.card_map,h.ok.quota v hv S hs]
    omega
  exact prod_rigid pos low (cap.trans (mid.trans upper))

theorem Stage.fullLocked (h : t.Stage r W f) (hv : v ∈ t.V) (a : t.Saturated r f v) :
    (∀ S ∈ prefixes t.F v, Full (t.U v S) (r.table v S)) ∧ t.Locked r f v := by
  obtain ⟨z,hz⟩ := h.ok.door_open h.ad.gates hv (f v)
  obtain ⟨c,hc⟩ := h.ok.move_control h.ad.wire hv z
  obtain ⟨e,he⟩ := h.ok.move_extra h.ad.wire hv c
  have q := a z hz c hc e he
  exact ⟨fun S hs => (q S hs).1,fun S hs u hu => ((q S hs).2.1 u hu).1⟩

theorem Stage.induct (h : t.Stage r W f) (v : BandSet) (hv : v ∈ t.V) :
    t.Saturated r f v := by
  suffices ∀ n : ℕ, ∀ u ∈ t.V, t.rank u = n → t.Saturated r f u from this _ v hv rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu rank
    refine h.saturate (v:=u) ?_ hu
    intro w hw less
    exact (h.fullLocked hw (ih (t.rank w) (less.trans_eq rank) w hw rfl)).2

theorem Stage.paths (h : t.Stage r W f) (hv : v ∈ t.V)
    (gate : z ∈ t.door r.gates v (f v)) (ctrl : t.DirectOK r.wire v z c)
    (hs : S ∈ prefixes t.F v) : t.PathFull r.wire v S z c := by
  obtain ⟨e,he⟩ := h.ok.move_extra h.ad.wire hv c
  exact (h.induct _ hv _ gate _ ctrl _ he _ hs).2.2

theorem Stage.tables_full (h : t.Stage r W f) :
    Full t.terminals (∑ v ∈ t.V, ∑ S ∈ prefixes t.F v, r.table v S) :=
  full_sum fun v hv => full_sum (h.fullLocked hv (h.induct v hv)).1

end
end Erdos1189.Dense.Dc.Data
