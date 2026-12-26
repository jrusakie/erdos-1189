import Erdos1189.DcScene

/-! A small address can point at a chosen leaf. The choice is made so
that attaining the lower bound forces all three quotas on that path. -/
namespace Erdos1189.Dense.Dc.Data
open Finset
open scoped Classical
noncomputable section

variable (t : Data)

def SmExact (v : BandSet) (i p : ℕ) (s : SmallInk) (z : ℕ) : Prop :=
  (atLetter s.start (t.G v) z).card = t.A v i - (t.F i).card ∧
  (s.latch p).card = t.cp v p - 1 ∧ (s.tip p).card = p - t.d v p

def smDomain (v : BandSet) (s : SmallInk) (a : Arm) (p : ℕ) :=
  openAt (s.tip p) (t.cp v p) p (a.c p)

structure AimSmall (v : BandSet) (i p : ℕ) (s : SmallInk) (z : ℕ) (a : Arm) : Prop where
  start : a.a ∈ openAt s.start (t.G v) (t.A v i) z
  latch : ∀ q ∈ t.F i, a.c q ∈ openAt (s.latch q) (t.A v i) (t.cp v q) a.a
  other : ∀ q ∈ t.F i, q ≠ p → t.smDomain v s a q = range q
  exact : (t.smDomain v s a p).card = t.d v p → t.SmExact v i p s z

variable {t} {i p z : ℕ} {v : BandSet} {s : SmallInk}

theorem point_address {F X : Scope} (hp : p ∈ F) (cap : F.card ≤ X.card) (r : Word) :
    ∃ a ∈ X, (∀ q ∈ F, q ≠ p → a ≠ r q) ∧ (a = r p → X.card = F.card) := by
  rcases cap.eq_or_lt with e|k
  · obtain ⟨a,ma,na⟩ := outside_image r ((card_erase_lt_of_mem hp).trans_le cap)
    exact ⟨a,ma,fun q hq n => na q (mem_erase.mpr ⟨n,hq⟩),fun _ => e.symm⟩
  obtain ⟨a,ma,na⟩ := outside_image r k
  exact ⟨a,ma,fun q hq _ => na q hq,fun h => False.elim (na _ hp h)⟩

theorem Sound.aim_small (h : t.Sound) (pay : t.SmPaid v i s)
    (hv : v ∈ t.V) (hi : i ∈ t.small v) (hp : p ∈ t.F i) (z : ℕ) :
    ∃ a, t.AimSmall v i p s z a := by
  obtain ⟨room,size⟩ := h.small_size v hv i hi
  obtain ⟨r,light⟩ := h.lights hv hi pay
  obtain ⟨u,mu,no,rigid⟩ := point_address hp (openAt_lb pay.start room.le (t.G v) z) r
  let D (q : ℕ) := openAt (s.latch q) (t.A v i) (t.cp v q) u
  have pos (q : ℕ) (hq : q ∈ t.F i) : (D q).Nonempty :=
    openAt_some ((pay.latch q hq).trans_lt (by have := (size q hq).1; omega)) _ _
  have opt : ∃ c ∈ D p, (openAt (s.tip p) (t.cp v p) p c).card = t.d v p →
      t.SmExact v i p s z := by
    by_cases exactAll : ∀ c ∈ D p, (openAt (s.tip p) (t.cp v p) p c).card = t.d v p
    · obtain ⟨c,hc⟩ := pos _ hp
      have low := (size _ hp).2
      have e (b : ℕ) (hb : b ∈ D p) :=
        openAt_eq (pay.tip _ hp) low.le (exactAll b hb)
      have cap : (D p).card ≤ 1 :=
        full_at_unique (Nat.sub_pos_of_lt low) (pay.tip p hp) (fun b hb => (e b hb).2)
      have dc : (D p).card = 1 := Nat.le_antisymm cap (card_pos.mpr (pos p hp))
      have cp : 1 ≤ t.cp v p := by have := (size p hp).1; omega
      have eq : u = r p := by
        by_contra hn
        obtain ⟨b,hb,none⟩ := light p hp u hn
        have a := exactAll b hb
        rw [openAt_free none,card_range] at a
        omega
      exact ⟨c,hc,fun _ => ⟨(openAt_eq pay.start room.le (rigid eq)).2,
        (openAt_eq (pay.latch p hp) cp dc).1,(e c hc).1⟩⟩
    push Not at exactAll
    obtain ⟨c,hc,ne⟩ := exactAll
    exact ⟨c,hc,fun e => False.elim (ne e)⟩
  obtain ⟨c,hc,ec⟩ := opt
  have pcs (q : ℕ) (hq : q ∈ t.F i) : ∃ a ∈ D q, q ≠ p → a ∉ projected (s.tip q) (t.cp v q) := by
    by_cases e : q = p
    · subst q
      exact ⟨c,hc,fun n => False.elim (n rfl)⟩
    obtain ⟨a,ha,na⟩ := light q hq u (no q hq e)
    exact ⟨a,ha,fun _ => na⟩
  choose! b hb nb using pcs
  let C := Function.update b p c
  refine ⟨⟨u,C⟩,mu,?_,?_,?_⟩
  · intro q hq
    change C q ∈ D q
    by_cases eq : q = p
    · simpa [C,eq] using hc
    simpa [C,eq] using hb q hq
  · intro q hq n
    simpa [smDomain,C,n] using openAt_free (nb q hq n) (p:=q)
  intro k
  exact ec (by simpa [smDomain,C] using k)

end
end Erdos1189.Dense.Dc.Data
