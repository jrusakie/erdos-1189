import Erdos1189.SweepRow
/-! Transposition commutes with forming the projected cubes in arbitrary characteristic. -/
namespace Erdos1189.Sweep
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}

noncomputable section
open scoped Classical

abbrev Vector (K : Type) [Field K] := Chain K Unit
abbrev Reader (K : Type) [Field K] := Vector K →ₗ[K] K

def vector (K : Type) [Field K] (r : ℕ) (e : Index) : Vector K := parse K Unit (row r e)

theorem parse_at (K Z : Type) [Field K] (b : Index)
    (h : C.Nodup) (f : ∀ t ∈ C, t.2 = 1) :
    parse K Z C (b,[]) = if (b,1) ∈ C then 1 else 0 := by
  induction C with
  | nil => simp [parse]
  | cons u C ih =>
    obtain ⟨v,t⟩ := List.nodup_cons.mp h
    rcases u with ⟨a,y⟩
    have e : y = 1 := f _ List.mem_cons_self
    subst y
    have q := ih t (fun z m => f z (List.mem_cons_of_mem _ m))
    rw [parse,Finsupp.add_apply,Finsupp.smul_apply,q]
    by_cases g : b = a
    · subst b
      simp [v,cell]
    simp [cell,g]

theorem row_distinct (r : ℕ) (e : Index) : (row r e).Nodup :=
  (neighbors_distinct r e).map (fun _ _ g => congrArg Prod.fst g)

theorem vector_at (K : Type) [Field K] (r : ℕ) (e b : Index) :
    vector K r e (b,[]) = if shape r e b then 1 else 0 := by
  simp only [vector,parse_at K _ _ (row_distinct ..) row_ones,row_mem]

theorem vector_nil (K : Type) [Field K] (r : ℕ) (e b : Index) (l : List Unit) (z : l ≠ []) :
    vector K r e (b,l) = 0 := by
  rw [vector]
  generalize row _ _ = C
  induction C with
  | nil => simp [parse]
  | cons a C ih =>
    rcases a with ⟨a,v⟩
    simp [parse,ih,cell,Ne.symm z]

theorem shape_in (d : u.Nodup) (h : On u.toFinset k r L e) (q : shape r e b) :
    b ∈ box k r u := by
  have t := Finsupp.support_mono (show b ≤ e from fun i => (q i).2.1)
  exact (mem_box d).mpr ⟨⟨t.trans h.1.1,(card_le_card t).trans h.1.2⟩,fun i _ => (q i).1⟩

theorem shape_iff (d : u.Nodup) (h : On u.toFinset k r L e) (g : b ∈ box k r u) :
    (e,1) ∈ balance L (vertices k b u) ↔ shape r e b := by
  obtain ⟨w,z⟩ := (mem_box d).mp g
  rw [Phase.member d w]
  refine ⟨fun a i => ⟨?_,a.2.2.2 i⟩,fun s => ⟨rfl,h.2.2,h.1,fun i => (s i).2⟩⟩
  by_cases q : i ∈ b.support
  · exact z _ (List.mem_toFinset.mp (w.1 q))
  exact (Finsupp.notMem_support_iff.mp q).le.trans (Nat.zero_le _)

theorem transpose (K Z : Type) [Field K] (d : u.Nodup) (h : On u.toFinset k r L e)
    (g : b ∈ box k r u) :
    parse K Z (balance L (vertices k b u)) (e,[]) = vector K r e (b,[]) := by
  have w := ((mem_box d).mp g).1
  have p := List.Nodup.filter (fun t => decide (L ∣ load L (t : Index × ℚ).1)) (distinct d w.2)
  have f : ∀ t ∈ balance L (vertices k b u), Prod.snd t = 1 := by
    rintro ⟨c,v⟩ m
    exact ((Phase.member d w).mp m).1
  simp only [parse_at K Z e (C:=balance L (vertices k b u)) p f,shape_iff d h g,vector_at]

end

end Erdos1189.Sweep
