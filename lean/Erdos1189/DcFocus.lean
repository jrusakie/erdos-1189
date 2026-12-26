import Erdos1189.DcDomain

/-! Simultaneous pointing at an entire prefix. -/
namespace Erdos1189.Dense.Dc.Data
open Finset
open scoped Classical
noncomputable section

variable (t : Data)

structure Focus (s : Wire) (v : BandSet) (S : Scope) (z : ℕ)
    (a : ℕ → Arm) (b : Digits) : Prop where
  sm : ∀ i ∈ t.small v, ∀ p ∈ t.F i, p ∈ S →
    t.AimSmall v i p ((s.own v).small i) z (a i)
  lg : ∀ i ∈ t.large v, ∀ p ∈ t.F i, p ∈ S → t.AimBig s v i p z (b i)
  unused : ∀ i ∈ t.large t.bands, i ∉ t.large v →
     (∀ j < t.J, b i j < t.B i j) ∧ ∀ p ∈ t.F i, t.Roomy s i p (b i)

structure PathFull (s : Wire) (v : BandSet) (S : Scope) (z : ℕ) (c : Word) : Prop where
  sm : ∀ i ∈ t.small v, ∀ p ∈ t.F i, p ∈ S →
    t.SmExact v i p ((s.own v).small i) z
  lg : ∀ i ∈ t.large v, ∀ p ∈ t.F i, p ∈ S →
    t.DigitPaidAt s v i z ∧
    (∀ j < t.J, (s.common i p j).card = t.digitQuota p j) ∧
    (t.charge s v c p).card = t.Dp p - t.d v p

variable {t} {v : BandSet} {S : Scope} {z i p : ℕ} {a : ℕ → Arm}
    {b : Digits} {s : Wire} {c : Word}

theorem Sound.focus (h : t.Sound) (pay : t.WirePaid s) (hv : v ∈ t.V)
    (hs : S ∈ prefixes t.F v) (z : ℕ) : ∃ a b, t.Focus s v S z a b := by
  have sm (i : ℕ) (hi : i ∈ t.small v) :
      ∃ u, ∀ p ∈ t.F i, p ∈ S → t.AimSmall v i p ((s.own v).small i) z u := by
    obtain ⟨p,hp,_,unique⟩ := pref_point hs (small_mem.mp hi).1
    obtain ⟨u,hu⟩ := h.aim_small ((pay.own _ hv).small _ hi) hv hi hp z
    refine ⟨u,fun q hq m => ?_⟩
    rwa [unique _ hq m]
  have lg (i : ℕ) (hi : i ∈ t.large t.bands) :
      ∃ u : Word, (i ∈ t.large v → ∀ p ∈ t.F i, p ∈ S → t.AimBig s v i p z u) ∧
        (i ∉ t.large v → (∀ j < t.J, u j < t.B i j) ∧ ∀ p ∈ t.F i, t.Roomy s i p u) := by
    by_cases hz : i ∈ t.large v
    · obtain ⟨p,hp,_,unique⟩ := pref_point hs (large_mem.mp hz).1
      obtain ⟨u,hu⟩ := h.aim_big pay hv hz hp z
      refine ⟨u,fun _ q hq m => ?_,fun n => False.elim (n hz)⟩
      rwa [unique _ hq m]
    obtain ⟨u,hu⟩ := h.free_band pay hi
    exact ⟨u,fun m => False.elim (hz m),fun _ => hu⟩
  choose! A ha using sm
  choose! B hb nb using lg
  exact ⟨A,B,ha,fun i hi => hb i (large_band hv hi) hi,nb⟩

theorem Focus.legal (f : t.Focus s v S z a b) (hs : S ∈ prefixes t.F v) : t.Legal b := by
  intro i hi
  by_cases k : i ∈ t.large v
  · obtain ⟨p,hp,sp,_⟩ := pref_point hs (large_mem.mp k).1
    exact fun j hj => openAt_lt ((f.lg i k p hp sp).allowed j hj)
  exact (f.unused i hi k).1

theorem Sound.domain_low (h : t.Sound) (pay : t.WirePaid s) (hv : v ∈ t.V)
    (hs : S ∈ prefixes t.F v) (c : Word) (a : ℕ → Arm) (b : Digits) (p : ℕ) (hp : p ∈ S) :
    t.d v p ≤ (t.domain s v c a b p).card := by
  obtain ⟨i,hi,m⟩ := mem_biUnion.mp (pref_sub hs hp)
  rcases le_or_gt i (200*t.D) with k|k
  · have lo := small_mem.mpr ⟨hi,k⟩
    rw [h.domain_small hv lo m]
    exact openAt_lb (((pay.own _ hv).small _ lo).tip _ m) ((h.small_size _ hv _ lo).2 _ m).2.le _ _
  have lt := large_mem.mpr ⟨hi,k⟩
  rw [h.domain_big (large_band hv lt) m]
  exact h.big_low pay hv lt m _ _

theorem Focus.wide (f : t.Focus s v S z a b) (h : t.Sound) (pay : t.WirePaid s)
    (hv : v ∈ t.V) (hs : S ∈ prefixes t.F v) (c : Word) (hp : p ∈ t.leaves) (np : p ∉ S) :
    p ≤ 8 * t.J * (t.domain s v c a b p).card := by
  obtain ⟨i,hi,m⟩ := mem_biUnion.mp hp
  by_cases k : i ∈ t.large t.bands
  · rw [h.domain_big k m]
    apply h.big_wide pay hv k m
    by_cases e : i ∈ t.large v
    · obtain ⟨q,hq,sq,_⟩ := pref_point hs (large_mem.mp e).1
      exact (f.lg i e q hq sq).room _ m fun eq => np (eq.symm ▸ sq)
    exact (f.unused i k e).2 _ m
  have eq : t.domain s v c a b p = range p := by
    by_cases e : i ∈ t.small v
    · obtain ⟨q,hq,sq,_⟩ := pref_point hs (small_mem.mp e).1
      rw [h.domain_small hv e m]
      exact (f.sm i e q hq sq).other _ m fun eq => np (eq.symm ▸ sq)
    simp [domain,h.which_eq hi m,k,e]
  rw [eq,card_range]
  exact Nat.le_mul_of_pos_left _ (by have := h.J_pos; omega)

theorem Focus.force (f : t.Focus s v S z a b) (h : t.Sound) (pay : t.WirePaid s)
    (hv : v ∈ t.V) (exactSize : ∀ p ∈ S, (t.domain s v c a b p).card = t.d v p) :
    t.PathFull s v S z c := by
  constructor
  · intro i hi p hp sp
    apply (f.sm i hi p hp sp).exact
    simpa only [h.domain_small hv hi hp] using exactSize p sp
  intro i hi p hp sp
  have k := large_band hv hi
  have eq := exactSize p sp
  rw [h.domain_big k hp] at eq
  obtain ⟨e,q⟩ := h.big_rigid pay hv hi hp eq
  exact ⟨(f.lg i hi p hp sp).exact e,fun _ hj => h.digits_full pay k hp e hj,q⟩

end
end Erdos1189.Dense.Dc.Data
