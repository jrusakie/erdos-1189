import Erdos1189.Carve
/-! Stream the pool queries and explore a binary partition. -/
namespace Erdos1189.Transport.Split
open Finset Grid Direct Tiling
variable {A B C D G M R U T S H V Y J K : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

def survey (k : ℕ) : ℕ → Mask → Mask → Collection
  | 0,_,_ => ∅
  | n+1,R,D =>
    match Grid.Stream.query k D with
    | none => ∅
    | some G =>
      if G.card = k then {G}
      else best ((zones k G R D).biUnion fun B =>
        survey k n B.1 B.2)

theorem survey_small (k n : ℕ) (R D : Mask) : (survey k n R D).card ≤ 1 := by
  cases n with
  | zero => simp [survey]
  | succ n =>
    rw [survey]
    split
    · simp
    · split
      · simp
      · exact best_small _

theorem survey_sound (v : ∀ i ∈ D, 1 < i) (m : A ∈ survey k n R D) :
    IsIrreducibleCoveringSet A ∧ A.card = k ∧ A ⊆ D := by
  induction n generalizing D R with
  | zero => simp [survey] at m
  | succ n ih =>
    rw [survey] at m
    split at m
    · simp at m
    next G z =>
      rw [Grid.Stream.query_eq] at z
      split at m
      next c =>
        obtain rfl := mem_singleton.mp m
        exact ⟨ask_fresh v z,c,(ask_info v z).1.1⟩
      next _ =>
        obtain ⟨B,b,i⟩ := mem_biUnion.mp (best_OK m).1
        obtain ⟨w,c,s⟩ := ih (fun _ q => v _ (zone_inside b q)) i
        exact ⟨w,c,s.trans (zone_inside b)⟩

theorem survey_complete (v : ∀ i ∈ D, 1 < i) (f : D.card < n) (w : IsIrreducibleCoveringSet A)
    (c : A.card = k) (t : R ⊆ A) (s : A ⊆ D) :
    ∃ B ∈ survey k n R D, height B ≤ height A := by
  induction n generalizing D R with
  | zero => omega
  | succ n ih =>
    have a : Demand k D A := ⟨s,c.le,w.1⟩
    rw [survey]
    split
    next z =>
      rw [Grid.Stream.query_eq] at z
      exact (ask_none v a z).elim
    next G z =>
      rw [Grid.Stream.query_eq] at z
      obtain ⟨⟨l,_,u⟩,o⟩ := ask_info v z
      split
      · exact ⟨G,mem_singleton_self _,(o _ a).1⟩
      next e =>
        have r : ¬Leads G A := fun h => e ((same_degree h w u).trans c)
        obtain ⟨B,b,i,j⟩ := zone_full c t s r
        have small := card_lt_card (zone_tight (sub_leads l) b)
        obtain ⟨Y,y,q⟩ := ih (fun _ m => v _ (zone_inside b m)) (by omega) i j
        have p : Y ∈ (zones k G R D).biUnion (fun H =>
            survey k n H.1 H.2) := mem_biUnion.mpr ⟨B,b,y⟩
        obtain ⟨C,g,d⟩ := best_exists p
        exact ⟨C,g,d.1.trans q⟩

end Erdos1189.Transport.Split
