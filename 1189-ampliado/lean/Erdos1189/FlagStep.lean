import Erdos1189.RotationAnswer
namespace Erdos1189.Flags
open Finset Matrix Erdos1189.Register Erdos1189.Rotation
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A B : Finset ℕ} {a z : ℕ → ℕ}
    {M : Machine K ℕ}

/-! Working from the last site, retain nested spaces for all subwords
allowed by a mask and all those allowed by a proper submask. -/

abbrev Space (M : Machine K ℕ) := Submodule K (M.state → K)
abbrev State (M : Machine K ℕ) := Space M × Space M
abbrev Test (M : Machine K ℕ) := (M.state → K) →ₗ[K] K

def initial (M : Machine K ℕ) : State M :=
  (Submodule.span K {M.last}, ⊥)

def send (M : Machine K ℕ) (i j : ℕ) (V : Space M) : Space M :=
  V.map (M.turn i j).mulVecLin

def sendAll (M : Machine K ℕ) (i : ℕ) (V : Space M) : Space M :=
  ⨆ j : ↥(alphabet i), send M i j V

def skip (M : Machine K ℕ) (i : ℕ) (P : State M) : State M :=
  (send M i 0 P.1,send M i 0 P.2)

def allow (M : Machine K ℕ) (i : ℕ) (P : State M) : State M :=
  (sendAll M i P.1,sendAll M i P.2 ⊔ send M i 0 P.1)

def flow (M : Machine K ℕ) (S : Finset ℕ) : List ℕ → State M
  | [] => initial M
  | i::u => if i ∈ S then allow M i (flow M S u) else skip M i (flow M S u)

def seen (g : Test M) (V : Space M) := ¬ V ≤ LinearMap.ker g

def prior (g : Test M) (i j : ℕ) : Test M := g.comp (M.turn i j).mulVecLin

theorem on_first (g : Test M) :
    seen g (initial M).1 ↔ g M.last ≠ 0 := by
  simp [seen,initial,Submodule.span_le]

theorem on_either (g : Test M) (V W : Space M) :
    seen g (V ⊔ W) ↔ seen g V ∨ seen g W := by
  simp only [seen,sup_le_iff,not_and_or]

theorem on_send (g : Test M) (V : Space M) (i j : ℕ) :
    seen g (send M i j V) ↔ seen (prior g i j) V := by
  rw [seen,send,Submodule.map_le_iff_le_comap]
  rfl

theorem on_all (g : Test M) (V : Space M) (i : ℕ) :
    seen g (sendAll M i V) ↔ ∃ j ∈ alphabet i, seen (prior g i j) V := by
  rw [seen,sendAll,iSup_le_iff,not_forall]
  constructor
  · rintro ⟨j,e⟩
    exact ⟨j,j.2,(on_send g V i j).mp e⟩
  rintro ⟨j,h,e⟩
  exact ⟨⟨j,h⟩,(on_send g V i j).mpr e⟩

theorem nested (M : Machine K ℕ) (u : List ℕ) (S : Finset ℕ) :
    (flow M S u).2 ≤ (flow M S u).1 := by
  induction u with
  | nil => exact bot_le
  | cons i u ih =>
    rw [flow]
    split
    · apply sup_le
      · exact iSup_mono fun j => Submodule.map_mono ih
      exact le_iSup_of_le (⟨0,by simp [alphabet]⟩ : ↥(alphabet i)) le_rfl
    exact Submodule.map_mono ih

end
end Erdos1189.Flags
