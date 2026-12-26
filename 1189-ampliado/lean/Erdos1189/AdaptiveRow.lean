import Erdos1189.TapeResource
import Erdos1189.ShadowDepth
namespace Erdos1189.Adaptive
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

/-! Change only entries of one exact support. -/

def adjacent (r : ℕ) (e : Index) :=
  (neighbors r e).filter (fun b => decide (b.support = e.support))

def localRow (r : ℕ) (e : Index) : Col := (adjacent r e).map (fun b => (b,1))

theorem ones : ∀ a ∈ localRow r e, Prod.snd a = 1 := by
  intro a m
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
  rfl

theorem distinct (r : ℕ) (e : Index) : (localRow r e).Nodup :=
  (List.Nodup.filter _ (neighbors_distinct r e)).map (fun _ _ g => congrArg Prod.fst g)

noncomputable section
open scoped Classical

def line (K : Type) [Field K] (r : ℕ) (e : Index) : Vector K := parse K Unit (localRow r e)

theorem at_key (K : Type) [Field K] (r : ℕ) (e b : Index) :
    line K r e (b,[]) = if shape r e b ∧ b.support = e.support then 1 else 0 := by
  rw [line,parse_at K _ _ (distinct ..) ones]
  have h : (b,1) ∈ localRow r e ↔ shape r e b ∧ b.support = e.support := by
    simp [localRow,adjacent,mem_neighbors]
  simp only [h]

theorem back (K Z : Type) [Field K] (d : u.Nodup) (h : On u.toFinset k r L e)
    (m : b ∈ box k r u) :
    line K r e (b,[]) = parse K Z (stripe L k u b) (e,[]) := by
  have v := ((mem_box d).mp m).1
  have t : (stripe L k u b).Nodup :=
    List.Nodup.filter _ (List.Nodup.filter _ (Phase.distinct d v.2))
  have g : ∀ y ∈ stripe L k u b, Prod.snd y = 1 := by
    rintro ⟨a,y⟩ p
    exact (stripe_mem d m p).2.1
  rw [at_key,parse_at K _ _ t g]
  have z : (e,1) ∈ stripe L k u b ↔ shape r e b ∧ b.support = e.support := by
    refine ⟨fun f => ⟨(shape_iff d h m).mp (mem_clip.mp f).1,(stripe_mem d m f).1.symm⟩,?_⟩
    exact fun ⟨s,w⟩ => mem_clip.mpr ⟨(shape_iff d h m).mpr s,⟨w.symm.subset,h.1.2⟩⟩
  simp only [z]

theorem handles (K : Type) [Field K] {y : Chain K ↥(range (period U))}
    (t : y ∈ space K _ (diagonal U k)) :
    ∃ l : Reader K, ∀ i ∈ rows U k, l (line K (k+1) i) = y (i,[]) := by
  unfold space at t
  induction t using Submodule.span_induction with
  | mem x e =>
    obtain ⟨D,s,rfl⟩ := e
    obtain ⟨b,t,rfl⟩ := List.mem_map.mp s
    refine ⟨Finsupp.lapply (b,[]),fun i m => ?_⟩
    exact back K _ (sort_nodup _ _) (by rw [sort_toFinset]; exact mem_rows.mp m) t
  | zero => exact ⟨0,by simp⟩
  | add y z _ _ f g =>
    obtain ⟨l,a⟩ := f
    obtain ⟨m,b⟩ := g
    exact ⟨l+m,fun i t => by rw [LinearMap.add_apply,a i t,b i t,Finsupp.add_apply]⟩
  | smul t x _ h =>
    obtain ⟨l,a⟩ := h
    exact ⟨t • l,fun i e => by rw [LinearMap.smul_apply,a i e,Finsupp.smul_apply]⟩

theorem independent (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (h : e ∈ ledger U k (k+1)) (s : ¬ IsCoveringSet e.support) :
    ∃ l : Reader K, l (line K (k+1) e) = 1 ∧
      ∀ c ∈ ledger U k (k+1), c ≠ e → l (line K (k+1) c) = 0 := by
  have y : cell e [] ∈ space K ↥(range (period U)) (diagonal U k) :=
    Classical.byContradiction (fun g => s ((outside_iff η v (on_rows h)).mp g))
  obtain ⟨l,g⟩ := handles _ y
  exact ⟨l,by simp [g e (on_rows h),cell],fun c i t => by simp [g c (on_rows i),cell,t]⟩

end

end Erdos1189.Adaptive
