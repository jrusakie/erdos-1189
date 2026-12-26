import Erdos1189.LdData

/-! A lower bound on the number of placements avoiding the earlier proper
divisors. All earlier marks can be fixed arbitrarily. -/
namespace Erdos1189.Sieved.Meter.Spare
open Finset Grid
open scoped Classical
noncomputable section

private theorem lp_lcm {M h g : ℕ} (hh : 0 < h) (he : Nat.gcd (h*g) M = h) :
    Nat.lcm (h*g) M = M*g := by
  apply Nat.eq_of_mul_eq_mul_left hh
  calc
    h * Nat.lcm (h*g) M = (h*g)*M := by
      simpa only [he] using Nat.gcd_mul_lcm (h*g) M
    _ = h*(M*g) := by ac_rfl

private theorem lp_one {d M h g w b : ℕ} {S : Mask}
    (hd : 0 < d) (hm : M ∣ d) (hh : 0 < h)
    (dv : h*g ∣ d) (he : Nat.gcd (h*g) M = h)
    (hs : ∀ x ∈ S, x < d ∧ x ≡ w [MOD M] ∧ x ≡ b [MOD h*g]) :
    S.card * g ≤ d / M := by
  have lm := lp_lcm hh he
  have fac : M*g ∣ d := lm ▸ Nat.lcm_dvd dv hm
  have pos := Nat.pos_of_dvd_of_pos fac hd
  have small : S.card ≤ d / (M*g) := by
    conv_rhs => rw [← card_range (d / (M*g))]
    apply card_le_card_of_injOn (fun x => x / (M*g))
    · intro x hx
      rw [mem_coe,mem_range,Nat.div_lt_iff_lt_mul pos,Nat.div_mul_cancel fac]
      exact (hs _ hx).1
    · intro x hx y hy eq
      obtain ⟨_,xm,xe⟩ := hs _ hx
      obtain ⟨_,ym,ye⟩ := hs _ hy
      have r : x % (M*g) = y % (M*g) :=
        lm ▸ Nat.mod_lcm (xe.trans ye.symm) (xm.trans ym.symm)
      change x / (M*g) = y / (M*g) at eq
      have u := Nat.mod_add_div x (M*g)
      rw [r,eq,Nat.mod_add_div] at u
      exact u.symm
  rw [← Nat.div_div_eq_div_mul] at small
  exact (Nat.mul_le_mul_right _ small).trans (Nat.div_mul_le_self ..)

private def lp_slice (d M w : ℕ) : Mask :=
  (range d).filter fun z => z ≡ w [MOD M]

private theorem lp_slice_card {d M w : ℕ} (hd : 0 < d) (hm : M ∣ d) :
    d / M ≤ (lp_slice d M w).card := by
  have mp := Nat.pos_of_dvd_of_pos hm hd
  conv_lhs => rw [← card_range (d / M)]
  apply card_le_card_of_injOn (fun j => w % M + M*j)
  · intro j hj
    have l : M*(j+1) ≤ M*(d/M) := Nat.mul_le_mul_left M (mem_range.mp hj)
    rw [Nat.mul_div_cancel' hm,Nat.mul_succ] at l
    have r := Nat.mod_lt w mp
    refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
    · change w % M + M*j < d
      omega
    · change (w % M + M*j) % M = w % M
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  · intro i _ j _ eq
    exact Nat.eq_of_mul_eq_mul_left mp (Nat.add_left_cancel eq)

/-- The row of modulus h*g is billed to this pair only for its actual gcd. -/
private def lp_hits (d M w : ℕ) (a : Grid.Choice) (h g : ℕ) : Mask :=
  if h*g ∣ d ∧ Nat.gcd (h*g) M = h then
    (lp_slice d M w).filter fun x => x ≡ a (h*g) [MOD h*g]
  else ∅

private def lp_loss (d H B M w : ℕ) (a : Grid.Choice) : Mask :=
  (Icc 1 H).biUnion fun h => (Ioc B d).biUnion (lp_hits d M w a h)

private theorem lp_cover {d H B M w : ℕ} {D : Mask} {a : Grid.Choice}
    (hd : 0 < d) (v : ∀ e ∈ D, 1 < e)
    (hm : M ∣ d) (mh : M ≤ H) (rough : ∀ g : ℕ, 1 < g → g ∣ d/M → B < g)
    (hw : w ∈ free D a d) :
    lp_slice d M w ⊆ free D a d ∪ lp_loss d H B M w a := by
  have mp := Nat.pos_of_dvd_of_pos hm hd
  intro x hx
  by_cases hit : x ∈ lp_loss d H B M w a
  · exact mem_union_right _ hit
  refine mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩)
  intro e he l de ex
  have em : ¬ e ∣ M := fun hem =>
    (mem_filter.mp hw).2 e he l de (((mem_filter.mp hx).2.symm.of_dvd hem).trans ex)
  let h := Nat.gcd e M
  let g := e / h
  have hh : h ∣ M := Nat.gcd_dvd_right e M
  have hp := Nat.pos_of_dvd_of_pos hh mp
  have eq : h*g = e := Nat.mul_div_cancel' (Nat.gcd_dvd_left e M)
  have cg : Nat.gcd (h*g) M = h := by rw [eq]
  have iv : h*g ∣ d := by rw [eq]; exact de
  have gd : g ∣ d / M := by
    apply Nat.dvd_of_mul_dvd_mul_left mp
    rw [Nat.mul_div_cancel' hm,← lp_lcm hp cg]
    exact Nat.lcm_dvd iv hm
  have ge : g ∣ e := by rw [← eq]; exact dvd_mul_left _ _
  have gp : 0 < g := Nat.pos_of_dvd_of_pos ge (zero_lt_one.trans (v e he))
  have gne : g ≠ 1 := by
    intro hg
    apply em
    rw [← eq,hg,mul_one]
    exact hh
  have hi : h ∈ Icc 1 H := mem_Icc.mpr ⟨hp,(Nat.le_of_dvd mp hh).trans mh⟩
  have gi : g ∈ Ioc B d :=
    mem_Ioc.mpr ⟨rough g (by omega) gd,Nat.le_of_dvd hd (ge.trans de)⟩
  apply hit
  refine mem_biUnion.mpr ⟨h,hi,mem_biUnion.mpr ⟨g,gi,?_⟩⟩
  rw [lp_hits,ite_eq_left ⟨iv,cg⟩,eq]
  exact mem_filter.mpr ⟨hx,ex⟩

private theorem lp_each {d M w h g : ℕ} {a : Grid.Choice}
    (hd : 0 < d) (hm : M ∣ d) (hh : 0 < h) (hg : 0 < g) :
    ((lp_hits d M w a h g).card : ℝ) ≤
      ((d / M : ℕ) : ℝ) * (if h*g ∣ d then (1:ℝ) / g else 0) := by
  by_cases dv : h*g ∣ d
  · rw [ite_eq_left dv]
    by_cases he : Nat.gcd (h*g) M = h
    · have n : (lp_hits d M w a h g).card * g ≤ d / M := by
        apply lp_one (w := w) (b := a (h*g)) hd hm hh dv he
        rw [lp_hits,ite_eq_left ⟨dv,he⟩]
        intro x hx
        obtain ⟨xw,xe⟩ := mem_filter.mp hx
        obtain ⟨xr,xm⟩ := mem_filter.mp xw
        exact ⟨mem_range.mp xr,xm,xe⟩
      rw [← mul_div_assoc, mul_one]
      apply (le_div_iff₀ (Nat.cast_pos.mpr hg : (0:ℝ) < g)).mpr
      exact_mod_cast n
    · rw [lp_hits,ite_eq_right (fun v => he v.2),card_empty,Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr (Nat.cast_nonneg _))
  · simp [lp_hits,dv]

private theorem lp_total {d H B M w : ℕ} {a : Grid.Choice}
    (hd : 0 < d) (hm : M ∣ d) :
    ((lp_loss d H B M w a).card : ℝ) ≤ ((d / M : ℕ) : ℝ) * fee d H B := by
  have n : (lp_loss d H B M w a).card ≤
      ∑ h ∈ Icc 1 H, ∑ g ∈ Ioc B d, (lp_hits d M w a h g).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)
  have r : ((lp_loss d H B M w a).card : ℝ) ≤
      ((∑ h ∈ Icc 1 H, ∑ g ∈ Ioc B d, (lp_hits d M w a h g).card : ℕ) : ℝ) := by
    exact_mod_cast n
  simp only [Nat.cast_sum] at r
  refine r.trans ?_
  simp only [fee,mul_sum]
  exact sum_le_sum fun _ hh => sum_le_sum fun _ hg =>
    lp_each hd hm (mem_Icc.mp hh).1 (Nat.zero_le B |>.trans_lt (mem_Ioc.mp hg).1)

/-- The witness may depend on the entire earlier assignment. -/
theorem free_count {d H B : ℕ} {D : Mask} {a : Grid.Choice}
    (hd : 0 < d) (v : ∀ e ∈ D, 1 < e) (h : Ready d H B)
    (gap : (free D a d).Nonempty) : d ≤ 2 * H * (free D a d).card := by
  obtain ⟨M,hm,mh,rough,fee_le⟩ := h
  obtain ⟨w,hw⟩ := gap
  have cover := lp_cover hd v hm mh rough hw
  have many := ((lp_slice_card (w := w) hd hm).trans (card_le_card cover)).trans
    (card_union_le ..)
  have price := (lp_total (w := w) (a := a) hd hm).trans
    (mul_le_mul_of_nonneg_left fee_le (Nat.cast_nonneg _))
  have loss : 2 * (lp_loss d H B M w a).card ≤ d / M := by
    have r : 2 * ((lp_loss d H B M w a).card : ℝ) ≤ ((d / M : ℕ) : ℝ) := by
      linarith
    exact_mod_cast r
  have rest : d / M ≤ 2 * (free D a d).card := by omega
  calc
    d = M * (d/M) := (Nat.mul_div_cancel' hm).symm
    _ ≤ H * (2 * (free D a d).card) := Nat.mul_le_mul mh rest
    _ = 2 * H * (free D a d).card := by ac_rfl

end
end Erdos1189.Sieved.Meter.Spare
