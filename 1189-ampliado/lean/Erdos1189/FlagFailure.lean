import Erdos1189.BadPrime
import Erdos1189.PrimeAnswer
/-! An error in the whole-matrix test also affects the all-degrees rule. -/
namespace Erdos1189.Camino
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase
open scoped Classical
variable {K Z : Type} [Field K] {L k m j n s i r z p q : ℕ} {a f : ℕ → ℕ} {U X Y : Finset ℕ}
    {u : List ℕ} {b c : Index} {ξ : K} {C : Col}

open Row Modular

theorem to_diagonal (K : Type) [Field K] [DecidableEq K]
    (h : initial K (table U k (k+1)) 0 = false) : (flags K U k).Nonempty := by
  let L := period U
  let u := U.sort (· ≤ ·)
  have f : u.Nodup := sort_nodup _ _
  have s : u.toFinset = U := sort_toFinset _ _
  rw [initial,table,outside_over (RingHom.id K) _ L (grid_ones f),separator] at h
  obtain ⟨l,a,t⟩ := h
  obtain ⟨e,m⟩ := Row.origin l a u.toFinset k (k+1)
  have y : e ∈ rows U k := mem_rows.mpr (by simpa only [s] using m.1)
  refine ⟨e,?_⟩
  unfold flags
  dsimp only
  rw [List.mem_toFinset,List.mem_filter,one_elimination (Nat.lt_succ_self _),Bool.not_eq_true']
  refine ⟨y,?_⟩
  change initial K (diagonal U k) e = false
  rw [initial,outside_over (RingHom.id K) _ L row_ones,separator]
  refine ⟨l.comp (projectTo (· = e.support)),?_,?_⟩
  · rw [LinearMap.comp_apply,onto_cell,ite_eq_left rfl]
    exact m.2.1
  intro C z
  obtain ⟨b,w,rfl⟩ := List.mem_map.mp z
  rw [LinearMap.comp_apply,←through]
  by_cases q : b.support = e.support
  · rw [stripe_hit f w q,stripe]
    refine (read_clip l ?_).trans (t _ (List.mem_map.mpr ⟨b,w,rfl⟩))
    intro c v g x
    obtain ⟨z,d⟩ := in_cube f w g
    have r := m.2.2 c z x
    rw [←q] at r
    exact ⟨(eq_of_subset_of_card_le d r).symm.subset,z.1.2⟩
  rw [stripe_miss f w q,parse,map_zero]

theorem false_flag :
    (flags (ZMod 2) group 10).Nonempty ∧ marked group 10 = ∅ := by
  refine ⟨to_diagonal _ (two _),eq_empty_iff_forall_notMem.mpr ?_⟩
  intro e h
  obtain ⟨m,_,f,g⟩ := (mem_marked valid).mp h
  exact loses ⟨valid,f,fun x => by
    obtain ⟨d,v,r⟩ := g x
    exact ⟨d,m.1.1 v,r⟩⟩

end
end Erdos1189.Camino
