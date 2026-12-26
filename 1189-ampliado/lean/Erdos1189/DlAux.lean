import Erdos1189.DlPrimeSpace

/-! Simultaneous availability of all indexed auxiliary prime coordinates. -/
namespace Erdos1189.Dense
open Finset Filter
open scoped Classical
noncomputable section

theorem supplyB (D : ℕ) : ∀ᶠ n : ℕ in atTop, ∃ B, BSupply n D B := by
  let L := 600*D
  filter_upwards [Dl.band_enough (L*L) (by decide : 0 < 2)] with n available
  let S := (range L) ×ˢ (range L)
  have size : S.card ≤ (band n 2).card := by simpa [S] using available
  obtain ⟨f,valid,inj⟩ := Dl.allocate size
  have mem {i j : ℕ} (hi : i < L) (hj : j < L) : (i,j) ∈ S :=
    mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩
  refine ⟨fun i j => f (i,j),⟨fun _ hi _ hj => valid _ (mem hi hj),?_⟩⟩
  intro i hi j hj k hk r hr he
  exact Prod.mk.inj (inj (mem hi hj) (mem hk hr) he)

theorem supplyGA {D : ℕ} (hD : 100 ≤ D) (V : Pattern) :
    ∀ᶠ n : ℕ in atTop, ∃ G A, GASupply n D V G A := by
  filter_upwards [Dl.band_enough V.card (by omega : 0 < 200*D),
      Dl.band_enough (8*V.card) (by omega : 200*D-100 < 200*D-10),
      eventually_ge_atTop 1] with n gates addresses np
  let L := n^(200*D-100)
  let S := V ×ˢ ((range 4) ×ˢ (range (L+1)))
  have cap : V.card ≤ (band n (200*D)).card := by simpa using gates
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
  refine ⟨g,fun v m i => a (v,m,i),⟨good,fun _ hv _ hw => one hv hw,?_,?_⟩⟩
  · intro v hv m hm i hi
    have row := ok _ (mem hv hm hi)
    rw [show 200*D-10+1 = 200*D-9 by omega] at row
    exact row
  intro v hv m hm i hi w hw r hr j hj e
  have both := Prod.mk.inj (unique (mem hv hm hi) (mem hw hr hj) e)
  exact ⟨both.1,Prod.mk.inj both.2⟩

end
end Erdos1189.Dense
