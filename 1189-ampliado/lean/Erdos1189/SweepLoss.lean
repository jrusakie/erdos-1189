import Erdos1189.SweepTranspose
/-! A losing support forces a fresh pivot, regardless of earlier incomparable supports. -/
namespace Erdos1189.Sweep
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

noncomputable section
open scoped Classical

def firstOn (K : Type) [Field K] (k : ℕ) (U : Mask) (S : Mask)
    (x : Chain K ↥(range (period U))) :=
  ∃ l : Reader K, ∀ e ∈ rows U k, ¬ S ⊂ e.support →
    l (vector K (k+1) e) = if e.support = S then x (e,[]) else 0

theorem piece (K : Type) [Field K] (S : Mask) (g : u.toFinset = U) (d : u.Nodup)
    (m : b ∈ box k (k+1) u) :
    firstOn K k U S (parse K _ (stripe (period U) k u b)) := by
  let L := period U
  have v := ((mem_box d).mp m).1
  have h : (stripe L k u b).Nodup :=
    List.Nodup.filter _ (List.Nodup.filter _ (distinct d v.2))
  have z : ∀ t ∈ stripe L k u b, Prod.snd t = 1 := by
    rintro ⟨a,y⟩ p
    exact (stripe_mem d m p).2.1
  by_cases q : b.support = S
  · refine ⟨Finsupp.lapply (b,[]),fun c i a => ?_⟩
    have t : On u.toFinset k (k+1) L c := by rw [g]; exact mem_rows.mp i
    change vector K (k+1) c (b,[]) = _
    rw [←transpose K ↥(range L) d t m]
    by_cases w : c.support = S
    · rw [ite_eq_left w,parse_at K _ _ h z]
      have f : ∀ y ∈ balance L (vertices k b u), Prod.snd y = 1 := by
        rintro ⟨e,x⟩ p
        exact ((Phase.member d v).mp p).1
      rw [parse_at K _ _ (C:=balance L (vertices k b u)) (List.Nodup.filter _ (distinct d v.2)) f]
      have eq : Valid b.support k c := ⟨by rw [q,w],t.1.2⟩
      simp only [stripe,mem_clip,and_iff_left eq]
    have s : ¬ shape (k+1) c b := fun y => a (Finset.ssubset_iff_subset_ne.mpr
      ⟨q ▸ Finsupp.support_mono (show b ≤ c from fun i => (y i).2.1),Ne.symm w⟩)
    rw [transpose K _ d t m,vector_at,ite_eq_right s,ite_eq_right w]
  refine ⟨0,fun c i _ => ?_⟩
  rw [LinearMap.zero_apply]
  split
  next y =>
    have bad : (c,1) ∉ stripe L k u b := fun p => q ((stripe_mem d m p).1.symm.trans y)
    rw [parse_at K _ _ h z,ite_eq_right bad]
  rfl

theorem name_cell (K : Type) [Field K] (S : Mask)
    {y : Chain K ↥(range (period U))} (h : y ∈ space K _ (diagonal U k)) :
    firstOn K k U S y := by
  unfold space at h
  induction h using Submodule.span_induction with
  | mem x e =>
    obtain ⟨D,s,rfl⟩ := e
    obtain ⟨b,t,rfl⟩ := List.mem_map.mp s
    exact piece K S (sort_toFinset ..) (sort_nodup ..) t
  | zero => exact ⟨0,by simp⟩
  | add y z _ _ f g =>
    obtain ⟨l,a⟩ := f
    obtain ⟨m,b⟩ := g
    refine ⟨l+m,fun i t w => ?_⟩
    rw [LinearMap.add_apply,a i t w,b i t w,Finsupp.add_apply]
    split <;> simp
  | smul t x _ h =>
    obtain ⟨l,a⟩ := h
    refine ⟨t • l,fun i e w => ?_⟩
    rw [LinearMap.smul_apply,a i e w,Finsupp.smul_apply]
    split <;> simp

theorem pivot_if_loss (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (h : e ∈ rows U k) (s : ¬ IsCoveringSet e.support) :
    ∃ l : Reader K, l (vector K (k+1) e) = 1 ∧
      ∀ c ∈ rows U k, c ≠ e → ¬e.support ⊂ c.support → l (vector K (k+1) c) = 0 := by
  have y : cell e [] ∈ space K ↥(range (period U)) (diagonal U k) :=
    Classical.byContradiction (fun g => s ((outside_iff η v h).mp g))
  obtain ⟨l,g⟩ := name_cell K e.support y
  refine ⟨l,?_,fun c i t a => ?_⟩
  · simp [g e h (by simp),cell]
  rw [g c i a]
  split <;> simp [cell,t]

end

end Erdos1189.Sweep
