import Erdos1189.SelectiveBinary
namespace Erdos1189.Selective
open Finset
noncomputable section
open scoped Classical
open Erdos1189.Grid Erdos1189.Register Erdos1189.Indicator Matrix
variable {k i j n x : ℕ} {u w : List ℕ} {S T U D A : Mask}
    {M : Readout} {q : ℕ → ℚ} {l : List Mask}

/-! A catalogue of no more candidates than states suffices to
optimize; it depends on the objective. -/

def first (M : Readout) : (M.state → ℚ) →ₗ[ℚ] ℚ where
  toFun x := dotProduct M.first x
  map_add' _ _ := dotProduct_add ..
  map_smul' _ _ := dotProduct_smul ..

def winners (u : List ℕ) (M : Readout) (q : ℕ → ℚ) :=
  ((bank M q u).toFinset).filter (fun S => score M u (bits S) ≠ 0)

theorem respond (d : u.Nodup) (s : S ⊆ u.toFinset)
    (q : ℕ → ℚ) (g : (M.state → ℚ) →ₗ[ℚ] ℚ) (h : g (column M u S) ≠ 0) :
    ∃ T ∈ bank M q u, price q S ≤ price q T ∧ g (column M u T) ≠ 0 := by
  induction u generalizing S g with
  | nil =>
    have e : S = ∅ := by simpa using s
    subst S
    exact optimal (price q) g List.mem_cons_self h
  | cons i u ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp d
    have e : S.erase i ⊆ u.toFinset := by
      intro j m
      obtain ⟨a,b⟩ := mem_erase.mp m
      exact List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (s b))).resolve_left a)
    let w := g.comp (M.turn i (bits S i)).mulVecLin
    rw [ahead n] at h
    obtain ⟨T,m,p,j⟩ := ih d e w h
    have z : g (column M (i::u) (attachLike i S T)) ≠ 0 := by
      rw [attach_value n (inside m)]
      exact j
    obtain ⟨A,b,t,y⟩ := optimal (price q) g (forked m i S) z
    exact ⟨A,b,(more n (inside m) p).trans t,y⟩

theorem limit (u : List ℕ) (M : Readout) (q : ℕ → ℚ) :
    (winners u M q).card ≤ Register.width M :=
  (card_filter_le ..).trans ((List.toFinset_card_le _).trans (bank_width ..))

theorem eligible (h : S ∈ winners u M q) :
    S ⊆ u.toFinset ∧ score M u (bits S) ≠ 0 :=
  ⟨inside (List.mem_toFinset.mp (mem_filter.mp h).1),(mem_filter.mp h).2⟩

theorem enough (d : u.Nodup) (s : S ⊆ u.toFinset)
    (q : ℕ → ℚ) (h : score M u (bits S) ≠ 0) :
    ∃ T ∈ winners u M q, price q S ≤ price q T := by
  obtain ⟨T,m,a,b⟩ := respond (M:=M) d s q (first M) h
  exact ⟨T,mem_filter.mpr ⟨List.mem_toFinset.mpr m,b⟩,a⟩

end
end Erdos1189.Selective
