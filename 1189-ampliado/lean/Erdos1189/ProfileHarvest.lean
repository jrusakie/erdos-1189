import Erdos1189.ProfileMatching
namespace Erdos1189.Profile
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open Transport Transport.Direct
variable {y : ℕ} {w : Index → FieldAt k} {F : Collection}
variable {f : ℕ → Mask} {Q : Mask → Prop} [DecidablePred Q] {B : Raw R} {M : List Index}
    {G : Mask} {y₀ : Index}

/-! Assign a single type to each coordinate. Track the multiset of
types actually used in the partial word, plus the charge. -/

variable {y' : Index}

def grade (f : ℕ → Mask) (L : ℕ) (e : Index) :=
  (load L e % L, types f e.support)

def eligible (Q : Mask → Prop) (L k : ℕ) (e : Index) :=
  e.support.card ≤ k ∧ L ∣ load L e ∧ Q e.support

instance (Q : Mask → Prop) [DecidablePred Q] (L k : ℕ) (e : Index) :
    Decidable (eligible Q L k e) := by
  unfold eligible; infer_instance

omit [DecidablePred Q] in
theorem same (gq : respects f Q) (s : e.support ⊆ D) (w : b.support ⊆ D)
    (t : Disjoint y'.support D) (q : grade f L b = grade f L e)
    (h : eligible Q L k (e+y')) :
    eligible Q L k (b+y') ∧ (b+y').support.card = (e+y').support.card := by
  have v : types f (b+y').support = types f (e+y').support := by
    have r : types f b.support = types f e.support := congrArg Prod.snd q
    rw [plus_support,plus_support,join (t.symm.mono_left w),join (t.symm.mono_left s),r]
  have a : (b+y').support.card = (e+y').support.card := by
    simpa only [types,card_def,Multiset.card_map] using congrArg Multiset.card v
  refine ⟨⟨a.le.trans h.1,?_,(gq _ _ v).mpr h.2.2⟩,a⟩
  have g : load L b % L = load L e % L := congrArg Prod.fst q
  have j := Nat.dvd_iff_mod_eq_zero.mp h.2.1
  rw [load_add,Nat.add_mod] at j
  rwa [Nat.dvd_iff_mod_eq_zero,load_add,Nat.add_mod,g]

open Erdos1189.Search
variable [DecidableEq R] {w₀ : Index → R} {a₀ : ℕ → List ℕ}

def harvest (R : Type) [Field R] [DecidableEq R] (f : ℕ → Mask)
    (L r : ℕ) (M : List Index) (a : ℕ → List ℕ) : List ℕ → List Index
  | [] => [0]
  | i::u =>
    compact (grade f L) (signal R r (i::u).toFinset M)
      (extendBy a i (harvest R f L r M a u))

theorem legal (m : b ∈ harvest R f L r M a₀ u) : b ∈ spells a₀ u := by
  induction u generalizing b with
  | nil => simpa [spells,Tape.opts,harvest] using m
  | cons i u ih =>
    rw [harvest] at m
    obtain ⟨c,g,v⟩ := List.mem_flatMap.mp (member _ _ m)
    obtain ⟨n,t,z⟩ := List.mem_map.mp v
    exact mem_spells.mpr ⟨c,ih g,n,t,by simpa [put_eq] using z⟩

omit [DecidablePred Q] in
theorem cheaper (gq : respects f Q) (d : u.Nodup) (m : listsAll M w₀)
    (g : e ∈ spells a₀ u) (t : Disjoint y'.support u.toFinset)
    (h : eligible Q L k (e+y')) (q : Adaptive.shortfall r w₀ (e+y') ≠ 0) :
    ∃ b ∈ harvest R f L r M a₀ u, eligible Q L k (b+y') ∧
      (b+y').support.card = (e+y').support.card ∧ Adaptive.shortfall r w₀ (b+y') ≠ 0 := by
  induction u generalizing e y' with
  | nil =>
    have : e = 0 := by simpa [spells,Tape.opts] using g
    subst e
    exact ⟨0,List.mem_cons_self,h,rfl,q⟩
  | cons i u ih =>
    obtain ⟨p,o⟩ := List.nodup_cons.mp d
    obtain ⟨c,v,n,l,rfl⟩ := mem_spells.mp g
    have j : Disjoint (step i n+y').support u.toFinset := by
      rw [plus_support,disjoint_union_left]
      refine ⟨?_,t.mono_right (by simp)⟩
      by_cases a : n = 0
      · simp [step,a]
      simp [step_support (i:=i) (Nat.pos_of_ne_zero a),p]
    rw [add_assoc] at h q
    obtain ⟨b,bm,bh,bc,bq⟩ := ih o v j h q
    rw [←add_assoc] at bh bq
    have x : b + step i n ∈ extendBy a₀ i (harvest R f L r M a₀ u) :=
      List.mem_flatMap.mpr ⟨b,bm,List.mem_map.mpr ⟨n,l,put_eq ..⟩⟩
    have s := ((Tape.opts_iff d).mp (mem_spells.mpr ⟨b,legal bm,n,l,rfl⟩)).1
    rw [harvest]
    obtain ⟨a,ma,ga,na⟩ := retain (grade f L) (signal R r (i::u).toFinset M)
      (Sweep.price (Search.cost w₀ r (i::u).toFinset y')) x (by rw [value m s t]; exact bq)
    have sa := ((Tape.opts_iff d).mp
      (legal (show a ∈ harvest R f L r M a₀ (i::u) by rw [harvest]; exact ma))).1
    obtain ⟨ha,ca⟩ := same gq s sa t ga bh
    rw [value m sa t] at na
    exact ⟨a,ma,ha,ca.trans (by simpa [add_assoc] using bc),na⟩

end Erdos1189.Profile
