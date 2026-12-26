import Erdos1189.DcSaturate

/-! Movement of one letter at a time forces the gates, the direct
neighbours and the residual prime quotas. -/
namespace Erdos1189.Dense.Dc.Data
open Finset
open scoped Classical
noncomputable section

variable {t : Data} {v : BandSet} {i p z j k : ℕ} {r : Scene}
    {f : BandSet → Word} {W : Finset Word} {c : Word}

theorem count_exact {L : Ink} {n q a : ℕ} (ub : L.card ≤ n)
    (eq : (atLetter L q a).card = n) : L.card = n :=
  Nat.le_antisymm ub (eq ▸ atLetter_card L q a)

theorem Stage.small_exact (h : t.Stage r W f) (hv : v ∈ t.V) (hi : i ∈ t.small v)
    (hp : p ∈ t.F i) (gate : z ∈ t.door r.gates v (f v)) :
    t.SmExact v i p ((r.wire.own v).small i) z := by
  obtain ⟨S,hs,sp⟩ := h.ok.extend v hv i (small_mem.mp hi).1 p hp
  obtain ⟨c,hc⟩ := h.ok.move_control h.ad.wire hv z
  exact (h.paths hv gate hc hs).sm _ hi _ hp sp

theorem Stage.big_exact (h : t.Stage r W f) (hv : v ∈ t.V) (hi : i ∈ t.large v)
    (hp : p ∈ t.F i) (gate : z ∈ t.door r.gates v (f v)) :
    t.DigitPaidAt r.wire v i z ∧ ∀ j < t.J, (r.wire.common i p j).card = t.digitQuota p j := by
  obtain ⟨S,hs,sp⟩ := h.ok.extend v hv i (large_mem.mp hi).1 p hp
  obtain ⟨c,hc⟩ := h.ok.move_control h.ad.wire hv z
  have a := (h.paths hv gate hc hs).lg _ hi _ hp sp
  exact ⟨a.1,a.2.1⟩

theorem Stage.gate_unique (h : t.Stage r W f) (hv : v ∈ t.V) :
    (t.door r.gates v (f v)).card ≤ 1 := by
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (h.ok.good.length v hv))
  obtain ⟨p,hp⟩ := h.ok.inhabited i (band_mem hv hi)
  rcases le_or_gt i (200*t.D) with k|k
  · have a := small_mem.mpr ⟨hi,k⟩
    exact full_at_unique (Nat.sub_pos_of_lt (h.ok.small_size v hv i a).1)
      (((h.ad.wire.own _ hv).small i a).start) (q:=t.G v)
      fun _ hz => (h.small_exact hv a hp hz).1
  have b := large_mem.mpr ⟨hi,k⟩
  have pos := h.ok.J_pos
  exact full_at_unique (Nat.sub_pos_of_lt ((h.ok.large_size i (large_band hv b)).2.2.1 0 pos))
    ((h.ad.wire.own _ hv).digit i b 0 pos) (q:=t.G v)
    fun _ hz => (h.big_exact hv b hp hz).1 0 pos

theorem Stage.gates_full (h : t.Stage r W f) : Full t.gates (t.doorRows r.gates) := by
  refine full_sum fun v hv => full_block ?_
  have := door_size (t:=t) r.gates v (f v)
  have := h.gate_unique hv
  have := h.ad.gates v hv
  omega

theorem Stage.extra_unique (h : t.Stage r W f) (hv : v ∈ t.V)
    (gate : z ∈ t.door r.gates v (f v)) (ctrl : t.DirectOK r.wire v z c)
    (hp : p ∈ t.E v) : (t.ESet r.wire v c p).card = 1 := by
  obtain ⟨S,hs,T,ht,pt⟩ := h.ok.extras_used _ hv _ hp
  obtain ⟨e,he⟩ := h.ok.move_extra h.ad.wire hv c
  have all := h.induct v hv z gate c ctrl
  have full := (all e he S hs).1
  obtain ⟨u,hu,eq⟩ := Multiset.mem_map.mp (Multiset.mem_of_le full ht)
  have same (a : ℕ) (ha : a ∈ t.ESet r.wire v c p) : a = u.2 p := by
    have read := ((all _ (he.move ha) S hs).2.1 u hu).2
    have m : p ∈ u.1 ∩ t.E v := mem_inter.mpr ⟨eq.symm ▸ pt,hp⟩
    simpa using read p m
  exact Nat.le_antisymm
    (card_le_one.mpr fun a ha b hb => (same _ ha).trans (same _ hb).symm)
    (card_pos.mpr ⟨e p,he p hp⟩)

theorem Stage.trim_active (h : t.Stage r W f) (hv : v ∈ t.V)
    (gate : z ∈ t.door r.gates v (f v)) (ctrl : t.DirectOK r.wire v z c)
    (hp : p ∈ t.reduced v) :
    (atLetter ((r.wire.own v).trim p) (t.C v p) (c (t.C v p))).card = t.reduction v p := by
  by_cases e : p ∈ t.E v
  · have cap := (h.ad.wire.own v hv).trim _ hp
    rw [reduction,ite_eq_left e] at cap ⊢
    have len : 1 ≤ p := le_trans (by decide : 1 ≤ 2) (h.ok.prime_size p (extra_prime hv e))
    exact (openAt_eq cap len (h.extra_unique hv gate ctrl e)).2
  obtain ⟨i,hi,pi⟩ := mem_biUnion.mp (mem_filter.mp ((mem_union.mp hp).resolve_left e)).1
  obtain ⟨S,hs,sp⟩ := h.ok.extend v hv i (large_mem.mp hi).1 p pi
  have eq := ((h.paths hv gate ctrl hs).lg i hi p pi sp).2.2
  simpa only [charge,ite_eq_left hp,reduction,ite_eq_right e] using eq

theorem Stage.feed_exact (h : t.Stage r W f) (hv : v ∈ t.V) (hk : k ∈ t.direct v) :
    ((r.wire.own v).feed k).card = k-1 := by
  obtain ⟨z,hz⟩ := h.ok.door_open h.ad.gates hv (f v)
  obtain ⟨c,hc⟩ := h.ok.move_control h.ad.wire hv z
  obtain ⟨p,hp,eq⟩ := mem_image.mp hk
  have cap : (t.CSet r.wire v z k).card ≤ 1 := by
    apply full_at_unique (h.ok.direct_pos hv hp) ((h.ad.wire.own v hv).trim _ hp) (q:=k)
    intro a ha
    have active := h.trim_active hv hz (hc.move ha) hp
    simpa only [eq,Function.update_self] using active
  have one : (t.CSet r.wire v z k).card = 1 :=
    Nat.le_antisymm cap (card_pos.mpr ⟨_,hc k hk⟩)
  exact (openAt_eq ((h.ad.wire.own _ hv).feed _ hk) (h.ok.c_pos hv hk) one).1

theorem Stage.trim_exact (h : t.Stage r W f) (hv : v ∈ t.V) (hp : p ∈ t.reduced v) :
    ((r.wire.own v).trim p).card = t.reduction v p := by
  obtain ⟨z,hz⟩ := h.ok.door_open h.ad.gates hv (f v)
  obtain ⟨c,hc⟩ := h.ok.move_control h.ad.wire hv z
  exact count_exact ((h.ad.wire.own _ hv).trim _ hp) (h.trim_active hv hz hc hp)

end
end Erdos1189.Dense.Dc.Data
