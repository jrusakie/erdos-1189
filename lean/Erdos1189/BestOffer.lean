import Erdos1189.Augment
import Erdos1189.Minimax
/-! Compute the least height, then the least degree at this height.
Every returned candidate is a genuine cover, by the scalar transfer. -/
namespace Erdos1189.Transport.Direct
open Finset Grid
variable {A B C D G M R U T : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

def height (A : Mask) := A.sup id

def Better (A B : Mask) := height A ≤ height B ∧ (height B ≤ height A → A.card ≤ B.card)

theorem better_refl (A : Mask) : Better A A := ⟨le_rfl,fun _ => le_rfl⟩

theorem Better.trans (r : Better A B) (s : Better B C) : Better A C :=
  ⟨r.1.trans s.1,fun t => (r.2 (s.1.trans t)).trans (s.2 (t.trans r.1))⟩

theorem height_le (t : ∀ i ∈ A, i ≤ d) : height A ≤ d := Finset.sup_le t

theorem below_height (m : d ∈ A) : d ≤ height A := Finset.le_sup (f:=id) m

theorem at_height (h : A.Nonempty) : IsGreatest (↑A : Set ℕ) (height A) := by
  obtain ⟨d,m,t⟩ := exists_max_image A id h
  have g : height A = d := (height_le t).antisymm (below_height m)
  exact ⟨g.symm ▸ m,fun _ q => below_height q⟩

def firsts (F : Collection) :=
  F.filter fun A => ∀ B ∈ F, height A ≤ height B

def best (F : Collection) :=
  if h : (firsts F).Nonempty then {readOne (firsts F) h} else (∅ : Collection)

theorem best_small (F : Collection) : (best F).card ≤ 1 := by
  unfold best
  split <;> simp

theorem firsts_full (h : F.Nonempty) : (firsts F).Nonempty := by
  obtain ⟨A,m,g⟩ := exists_min_image F height h
  exact ⟨A,mem_filter.mpr ⟨m,g⟩⟩

theorem best_OK (m : A ∈ best F) :
    A ∈ F ∧ ∀ B ∈ F, Better A B := by
  unfold best at m
  split at m
  next h =>
    obtain rfl := mem_singleton.mp m
    obtain ⟨a,b⟩ := readOne_info h
    obtain ⟨v,u⟩ := mem_filter.mp a
    exact ⟨v,fun B e => ⟨u B e,fun t => b _ (mem_filter.mpr
      ⟨e,fun C c => t.trans (u C c)⟩)⟩⟩
  · exact (notMem_empty _ m).elim

theorem best_exists (m : B ∈ F) : ∃ A ∈ best F, Better A B := by
  have h := firsts_full (show F.Nonempty from ⟨B,m⟩)
  have x : readOne (firsts F) h ∈ best F := by rw [best,dite_eq_left h]; exact mem_singleton_self _
  exact ⟨_,x,(best_OK x).2 _ m⟩

def Demand (k : ℕ) (D A : Mask) := A ⊆ D ∧ A.card ≤ k ∧ IsCoveringSet A

def options (k : ℕ) (D : Mask) := D.biUnion fun d => batch k (upto D d)

theorem options_sound (v : ∀ i ∈ D, 1 < i) (m : A ∈ options k D) : Demand k D A := by
  obtain ⟨d,_,b⟩ := mem_biUnion.mp m
  obtain ⟨u,c,t⟩ := batch_mem (fun i s => v _ (mem_upto.mp s).1) b
  exact ⟨u.trans (filter_subset _ _),c,t⟩

theorem options_complete (v : ∀ i ∈ D, 1 < i) (m : Demand k D A) :
    ∃ B ∈ options k D, Better B A := by
  let d := height A
  have t : d ∈ D := m.1 (at_height m.2.2.nonempty).1
  have w : A ⊆ upto D d := fun _ h => mem_upto.mpr ⟨m.1 h,below_height h⟩
  have o : ∀ i ∈ upto D d, 1 < i := fun i h => v i (mem_upto.mp h).1
  have l : (batch k (upto D d)).Nonempty :=
    Classical.byContradiction fun n => (batch_empty o).mp n _ w m.2.1 m.2.2
  obtain ⟨B,b⟩ := l
  obtain ⟨g,_,_,s⟩ := batch_info o b
  exact ⟨B,mem_biUnion.mpr ⟨d,t,b⟩,height_le (fun _ a => (mem_upto.mp (g a)).2),
    fun _ => s _ w m.2.1 m.2.2⟩

end Erdos1189.Transport.Direct
