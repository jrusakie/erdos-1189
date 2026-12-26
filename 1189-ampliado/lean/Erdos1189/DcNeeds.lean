import Erdos1189.DcMandatory

/-! Necessity in the complete product plan. -/
namespace Erdos1189.Dense.Dc.Data
open Finset
open scoped Classical
noncomputable section

variable {t : Data} {r : Scene} {f : BandSet → Word} {W : Finset Word}
    {v : BandSet} {i : ℕ}

theorem Stage.small_full (h : t.Stage r W f) (hv : v ∈ t.V) (hi : i ∈ t.small v) :
    Full (t.smallStock v i) (t.smRows v i ((r.wire.own v).small i)) := by
  obtain ⟨z,hz⟩ := h.ok.door_open h.ad.gates hv (f v)
  obtain ⟨p,hp⟩ := h.ok.inhabited i (band_mem hv (small_mem.mp hi).1)
  have pay := ((h.ad.wire.own _ hv).small i hi).start
  refine full_add (full_block (count_exact pay (h.small_exact hv hi hp hz).1)) ?_
  refine full_sum fun q hq => ?_
  obtain ⟨left,right⟩ := (h.small_exact hv hi hq hz).2
  exact full_add (full_block left) (full_block right)

theorem Stage.large_full (h : t.Stage r W f) (hv : v ∈ t.V) (hi : i ∈ t.large v) :
    Full (t.largeStock v i) (t.digRows v i ((r.wire.own v).digit i)) := by
  obtain ⟨z,hz⟩ := h.ok.door_open h.ad.gates hv (f v)
  obtain ⟨p,hp⟩ := h.ok.inhabited i (band_mem hv (large_mem.mp hi).1)
  refine full_sum fun j hj => full_block ?_
  exact count_exact ((h.ad.wire.own _ hv).digit i hi j (mem_range.mp hj))
    ((h.big_exact hv hi hp hz).1 j (mem_range.mp hj))

theorem Stage.own_full (h : t.Stage r W f) (hv : v ∈ t.V) :
    Full (t.controls v) (t.ownRows v (r.wire.own v)) := by
  refine full_add (full_add (full_sum fun _ hi => h.small_full hv hi)
    (full_sum fun _ hi => h.large_full hv hi)) (full_add ?_ ?_)
  · exact full_sum fun _ hc => full_block (h.feed_exact hv hc)
  exact full_sum fun _ hp => full_block (h.trim_exact hv hp)

theorem Stage.shared_full (h : t.Stage r W f) (hi : i ∈ t.large t.bands) :
    Full (t.sharedStock i) (t.hubRows i (r.wire.common i)) := by
  obtain ⟨bi,large⟩ := large_mem.mp hi
  obtain ⟨v,hv,m⟩ := mem_biUnion.mp bi
  have iv : i ∈ t.large v := large_mem.mpr ⟨m,large⟩
  obtain ⟨z,hz⟩ := h.ok.door_open h.ad.gates hv (f v)
  exact full_sum fun p hp => full_sum fun j hj =>
    full_block ((h.big_exact hv iv hp hz).2 _ (mem_range.mp hj))

theorem Stage.wire_full (h : t.Stage r W f) : Full t.wireStock (t.wireRows r.wire) :=
  full_add (full_sum fun _ hv => h.own_full hv) (full_sum fun _ hi => h.shared_full hi)

theorem Sound.needs (h : t.Sound) : Needs t.plan := by
  intro R paid cov
  obtain ⟨r,rfl,ad⟩ := split_scene (t:=t) paid
  obtain ⟨W,sig⟩ := h.signals ad.circuits
  obtain ⟨cycles,pure,f,sites⟩ := sig.capture ad.gates ad.pure h.ample
    (fun _ hw p => h.occupied ad cov sig hw p)
  have st : t.Stage r W f := ⟨h,ad,cov,sig,sites⟩
  have eq : t.plan = t.circuits + t.markerOnly + t.gates + t.wireStock + t.terminals := by
    simp only [plan,wireStock,add_assoc]
  rw [eq]
  exact full_add (full_add (full_add (full_add cycles (full_block pure)) st.gates_full)
    st.wire_full) st.tables_full

end
end Erdos1189.Dense.Dc.Data
