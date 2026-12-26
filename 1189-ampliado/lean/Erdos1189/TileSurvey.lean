import Erdos1189.Subboxes
/-! Look at one unrestricted optimum per visited pool. If it is short,
partition by its matching problem and forget it after visiting its children. -/
namespace Erdos1189.Transport.Tiling
open Finset Grid Direct
variable {A B C D G M R U T S H V Y J K : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

def ask (k : ℕ) (D : Mask) :=
  if h : (optimum k D).Nonempty then some (readOne (optimum k D) h) else none

theorem ask_none (v : ∀ i ∈ D, 1 < i) (m : Demand k D A) (z : ask k D = none) :
    False := by
  rw [ask,dite_eq_left (optimum_live v m)] at z
  contradiction

theorem ask_info (v : ∀ i ∈ D, 1 < i) (z : ask k D = some G) :
    Demand k D G ∧ ∀ B, Demand k D B → Better G B := by
  unfold ask at z
  split at z
  next h =>
    obtain rfl := Option.some.inj z
    exact optimum_info v h
  · contradiction

theorem ask_fresh (v : ∀ i ∈ D, 1 < i) (z : ask k D = some G) :
    IsIrreducibleCoveringSet G := by
  obtain ⟨⟨s,e,w⟩,o⟩ := ask_info v z
  refine ⟨w,fun B t l => ?_⟩
  have y := card_lt_card t
  exact y.not_ge ((o B ⟨t.1.trans s,y.le.trans e,l⟩).2
    (height_le fun _ h => below_height (t.1 h)))

def visit (k : ℕ) : ℕ → Mask → Mask → Collection
  | 0,_,_ => ∅
  | n+1,R,D =>
    match ask k D with
    | none => ∅
    | some G =>
      if G.card = k then {G}
      else best ((parts k G R D).biUnion fun B =>
        visit k n (R ∪ B) (ceiling G D B))

theorem visit_small (k n : ℕ) (R D : Mask) : (visit k n R D).card ≤ 1 := by
  cases n with
  | zero => simp [visit]
  | succ n =>
    rw [visit]
    split
    · simp
    · split
      · simp
      · exact best_small _

theorem visit_sound (v : ∀ i ∈ D, 1 < i) (m : A ∈ visit k n R D) :
    IsIrreducibleCoveringSet A ∧ A.card = k ∧ A ⊆ D := by
  induction n generalizing D R with
  | zero => simp [visit] at m
  | succ n ih =>
    rw [visit] at m
    split at m
    · simp at m
    next G z =>
      split at m
      next c =>
        obtain rfl := mem_singleton.mp m
        exact ⟨ask_fresh v z,c,(ask_info v z).1.1⟩
      next _ =>
        obtain ⟨B,b,i⟩ := mem_biUnion.mp (best_OK m).1
        obtain ⟨w,c,s⟩ := ih (fun _ q => v _ (part_sub b q)) i
        exact ⟨w,c,s.trans (part_sub b)⟩

theorem visit_complete (v : ∀ i ∈ D, 1 < i) (f : D.card < n) (w : IsIrreducibleCoveringSet A)
    (c : A.card = k) (t : R ⊆ A) (s : A ⊆ D) :
    ∃ B ∈ visit k n R D, height B ≤ height A := by
  induction n generalizing D R with
  | zero => omega
  | succ n ih =>
    have a : Demand k D A := ⟨s,c.le,w.1⟩
    rw [visit]
    split
    next z => exact (ask_none v a z).elim
    next G z =>
      obtain ⟨⟨l,_,u⟩,o⟩ := ask_info v z
      split
      · exact ⟨G,mem_singleton_self _,(o _ a).1⟩
      next e =>
        have r : ¬Leads G A := fun h => e ((same_degree h w u).trans c)
        obtain ⟨B,b,i,j⟩ := part_choose c t s r
        have small := card_lt_card (part_tight (sub_leads l) b)
        obtain ⟨Y,y,q⟩ := ih (fun _ m => v _ (part_sub b m)) (by omega) i j
        have p : Y ∈ (parts k G R D).biUnion (fun H =>
            visit k n (R ∪ H) (ceiling G D H)) := mem_biUnion.mpr ⟨B,b,y⟩
        obtain ⟨C,g,d⟩ := best_exists p
        exact ⟨C,g,d.1.trans q⟩

end Erdos1189.Transport.Tiling
