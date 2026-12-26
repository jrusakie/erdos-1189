import Erdos1189.SearchGrade
namespace Erdos1189.Search
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t M : List Index} {H : Finset Index} {P : Collection}

/-! Advance one letter at a time, keeping witnesses for a basis.
Only the representatives are ever extended. -/
variable [DecidableEq R] {w : Index → R} {y : Index} {f : ℕ → List ℕ}

def extendBy (f : ℕ → List ℕ) (i : ℕ) (a : List Index) :=
  a.flatMap (fun b => (f i).map (fun n => Span.put i n b))

def harvest (R : Type) [Field R] [DecidableEq R] (P : Collection)
    (L r : ℕ) (M : List Index) (f : ℕ → List ℕ) : List ℕ → List Index
  | [] => [0]
  | i::u =>
    compact (grade P L (i::u).toFinset) (signal R r (i::u).toFinset M)
      (extendBy f i (harvest R P L r M f u))

noncomputable def spells (f : ℕ → List ℕ) (u : List ℕ) := Tape.opts (fun i => (f i).toFinset) u

theorem mem_spells : e ∈ spells f (i::u) ↔
    ∃ c ∈ spells f u, ∃ n ∈ f i, c + step i n = e := by
  simp only [spells,Tape.opts,mem_image,Prod.exists,mem_product,
    List.mem_toFinset,Tape.join]
  constructor
  · rintro ⟨n,c,⟨a,t⟩,rfl⟩
    exact ⟨c,t,n,a,add_comm ..⟩
  rintro ⟨c,t,n,a,rfl⟩
  exact ⟨n,c,⟨a,t⟩,add_comm ..⟩

theorem legal (m : b ∈ harvest R P L r M f u) : b ∈ spells f u := by
  induction u generalizing b with
  | nil => simpa [spells,Tape.opts,harvest] using m
  | cons i u ih =>
    rw [harvest] at m
    obtain ⟨c,g,v⟩ := List.mem_flatMap.mp (member _ _ m)
    obtain ⟨n,t,z⟩ := List.mem_map.mp v
    exact mem_spells.mpr ⟨c,ih g,n,t,by simpa [put_eq] using z⟩

theorem cheaper (d : u.Nodup) (m : listsAll M w)
    (g : e ∈ spells f u) (t : Disjoint y.support u.toFinset)
    (h : eligible P L k (e+y)) (q : Adaptive.shortfall r w (e+y) ≠ 0) :
    ∃ b ∈ harvest R P L r M f u, eligible P L k (b+y) ∧
      (b+y).support.card = (e+y).support.card ∧ Adaptive.shortfall r w (b+y) ≠ 0 := by
  induction u generalizing e y with
  | nil =>
    have : e = 0 := by simpa [spells,Tape.opts] using g
    subst e
    exact ⟨0,List.mem_cons_self,h,rfl,q⟩
  | cons i u ih =>
    obtain ⟨p,o⟩ := List.nodup_cons.mp d
    obtain ⟨c,v,n,l,rfl⟩ := mem_spells.mp g
    have j : Disjoint (step i n+y).support u.toFinset := by
      rw [plus_support,disjoint_union_left]
      refine ⟨?_,t.mono_right (by simp)⟩
      by_cases a : n = 0
      · simp [step,a]
      simp [step_support (i:=i) (Nat.pos_of_ne_zero a),p]
    rw [add_assoc] at h q
    obtain ⟨b,bm,bh,bc,bq⟩ := ih o v j h q
    rw [←add_assoc] at bh bq
    have x : b + step i n ∈ extendBy f i (harvest R P L r M f u) :=
      List.mem_flatMap.mpr ⟨b,bm,List.mem_map.mpr ⟨n,l,put_eq ..⟩⟩
    have s := ((Tape.opts_iff d).mp (mem_spells.mpr ⟨b,legal bm,n,l,rfl⟩)).1
    rw [harvest]
    obtain ⟨a,ma,ga,na⟩ := retain (grade P L (i::u).toFinset) (signal R r (i::u).toFinset M)
      (price (cost w r (i::u).toFinset y)) x (by rw [value m s t]; exact bq)
    have sa := ((Tape.opts_iff d).mp
      (legal (show a ∈ harvest R P L r M f (i::u) by rw [harvest]; exact ma))).1
    obtain ⟨ha,ca⟩ := same s sa t ga bh
    rw [value m sa t] at na
    exact ⟨a,ma,ha,ca.trans (by simpa [add_assoc] using bc),na⟩

end Erdos1189.Search
