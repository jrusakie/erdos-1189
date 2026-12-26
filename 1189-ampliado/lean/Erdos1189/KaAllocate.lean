import Erdos1189.KaSlack

/-! Simultaneous prime allocation, with batch sizes that can vary
at each height. Indexing conventions are those of DlAux. -/
namespace Erdos1189.Dense.Km.Large
open Finset Filter
open scoped Classical
noncomputable section

variable {D n : ℕ} {V : Pattern} (h : Large D n)
include h

theorem digits : ∃ B, BSupply n D B := by
  let L := 600*D
  have large := h.ge
  have available : L*L ≤ (band n 2).card := by
    have e := h.band_many (by decide : 0 < 2) (by omega)
    rw [←sq]
    exact (h.prep (Nat.zero_le _)).2.2.1.trans (by simpa using e)
  let S := (range L) ×ˢ (range L)
  have size : S.card ≤ (band n 2).card := by simpa [S] using available
  obtain ⟨f,valid,inj⟩ := Dl.allocate size
  have mem {i j : ℕ} (hi : i < L) (hj : j < L) : (i,j) ∈ S :=
    mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩
  refine ⟨fun i j => f (i,j),⟨fun _ hi _ hj => valid _ (mem hi hj),?_⟩⟩
  intro i hi j hj k hk r hr he
  exact Prod.mk.inj (inj (mem hi hj) (mem hk hr) he)

theorem types (few : V.card ≤ 2^(600*D)) : ∃ G A, TypeSupply n D V G A := by
  have g := h.ge
  have np := h.npos
  have u := h.prep few
  have gates : V.card ≤ (band n (200*D-6)).card :=
    (show V.card ≤ n by omega).trans
      ((Nat.le_self_pow (by omega : 200*D-6-1 ≠ 0) _).trans (h.band_many (by omega) (by omega)))
  have addresses : 8*V.card*n^(200*D-100) ≤ (band n (200*D-10)).card := by
    refine (Nat.mul_le_mul_right _ u.2.1).trans ?_
    rw [←pow_succ']
    exact (Nat.pow_le_pow_right np (by omega : 200*D-100+1 ≤ 200*D-10-1)).trans
      (h.band_many (by omega) (by omega))
  let L := n^(200*D-100)
  let S := V ×ˢ ((range 4) ×ˢ (range (L+1)))
  have cap : V.card ≤ (band n (200*D-6)).card := gates
  have size : S.card ≤ (band n (200*D-10)).card := by
    have lp : 0 < L := pow_pos np _
    simp only [S,card_product,card_range]
    refine le_trans ?_ addresses
    calc
      _ ≤ V.card * (4*(2*L)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 8*V.card*L := by ring
  obtain ⟨g,good,one⟩ := Dl.allocate cap
  obtain ⟨a,ok,unique⟩ := Dl.allocate size
  have mem {v : BandSet} {m i : ℕ} (hv : v ∈ V) (hm : m < 4) (hi : i ≤ L) :
      (v,m,i) ∈ S := mem_product.mpr ⟨hv,mem_product.mpr
        ⟨mem_range.mpr hm,mem_range.mpr (Nat.lt_succ_iff.mpr hi)⟩⟩
  refine ⟨g,fun v m i => a (v,m,i),⟨?_,fun _ hv _ hw => one hv hw,?_,?_⟩⟩
  · intro v hv
    have e := good _ hv
    rwa [show 200*D-6+1 = 200*D-5 by omega] at e
  · intro v hv m hm i hi
    have row := ok _ (mem hv hm hi)
    rw [show 200*D-10+1 = 200*D-9 by omega] at row
    exact row
  intro v hv m hm i hi w hw r hr j hj e
  have both := Prod.mk.inj (unique (mem hv hm hi) (mem hw hr hj) e)
  exact ⟨both.1,Prod.mk.inj both.2⟩

theorem switches : ∃ f : ℕ → ℕ,
    (∀ i ≤ n, Rig.Bounds n (f i) (200*D) (200*D+1)) ∧
    ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j := by
  have ge := h.ge
  have g := h.nlarge
  have np := h.npos
  have cap : (range (n+1)).card ≤ (band n (200*D)).card := by
    rw [card_range]
    refine le_trans ?_ (h.band_many (by omega) (by omega))
    calc
      _ ≤ 2*n := by omega
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ g
      _ ≤ n^(200*D-1) := Nat.pow_le_pow_right np (by omega)
  obtain ⟨f,l,e⟩ := Dl.allocate cap
  exact ⟨f,fun _ hi => l _ (mem_range.mpr (Nat.lt_succ_iff.mpr hi)),fun _ hi _ hj =>
    e (mem_range.mpr (Nat.lt_succ_iff.mpr hi)) (mem_range.mpr (Nat.lt_succ_iff.mpr hj))⟩

theorem registers : ∃ L Z, Rig.Bounds n L 4 5 ∧ Rig.Bounds n Z 4 5 ∧ L ≠ Z := by
  have ge := h.ge
  have a : (range 2).card ≤ (band n 4).card := by
    rw [card_range]
    exact h.nlarge.trans ((Nat.le_self_pow (by decide : 4-1 ≠ 0) n).trans
      (h.band_many (by decide) (by omega)))
  obtain ⟨f,l,e⟩ := Dl.allocate a
  have p := mem_range.mpr (by decide : 0 < 2)
  have q := mem_range.mpr (by decide : 1 < 2)
  exact ⟨f 0,f 1,l _ p,l _ q,fun u => Nat.zero_ne_one (e p q u)⟩

end
end Erdos1189.Dense.Km.Large
