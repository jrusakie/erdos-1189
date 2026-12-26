import Erdos1189.Grow
import Erdos1189.Adaptive

/-! The negative side can be enlarged to sets which have *no*
winning subset of cardinality at most k. A larger winner is harmless.
The cap on the transfer is unchanged. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B D U : Mask} {d e k x : ℕ} {P N F : Collection}

def Dry (k : ℕ) (D : Mask) :=
  ∀ C ⊆ D, C.card ≤ k → ¬IsCoveringSet C
def Quiet (k : ℕ) (N : Collection) :=
  ∀ D ∈ N, (∀ a ∈ D, 1 < a) ∧ Dry k D

theorem Dry.pass (h : Dry k D) (v : ∀ a ∈ D, 1 < a)
    (g : Leads A D) (s : A.card ≤ k) : ¬IsCoveringSet A := by
  intro c
  obtain ⟨B,b,e,w⟩ := g.transfer c v
  exact h B b (e.le.trans s) w

theorem Negative.quiet (n : Negative N) (k : ℕ) : Quiet k N :=
  fun _ m => ⟨(n _ m).1,fun _ s _ w => (n _ m).2 (extend_cover w (n _ m).1 s)⟩

theorem quiet_sound (p : Positive k P) (n : Quiet k N) (ok : Screen k U P N)
    (ir : IsIrreducibleCoveringSet A) (c : A.card = k) (s : A ⊆ U) : False := by
  obtain ⟨D,m,r⟩ := ok _ (p.open_of ir c s)
  exact (n D m).2.pass (n D m).1 r c.le ir.1

theorem quiet_exact (v : ∀ i ∈ U, 1 < i) :
    (¬∃ A ⊆ U, IsIrreducibleCoveringSet A ∧ A.card = k) ↔
      ∃ P N, Positive k P ∧ Quiet k N ∧ Screen k U P N := by
  constructor
  · intro l
    obtain ⟨P,N,p,n,s⟩ := (screen_exact v).mp l
    exact ⟨P,N,p,n.quiet _,s⟩
  · rintro ⟨P,N,p,n,s⟩ ⟨A,t,i,e⟩
    exact quiet_sound p n s i e t

@[irreducible] def batch (k : ℕ) (D : Mask) : Collection :=
  Scalar.takeOne k D

theorem batch_info (v : ∀ i ∈ D, 1 < i) (m : A ∈ batch k D) :
    A ⊆ D ∧ A.card ≤ k ∧ IsCoveringSet A ∧
    ∀ B ⊆ D, B.card ≤ k → IsCoveringSet B → A.card ≤ B.card :=
  Scalar.take_ok v (by unfold batch at m; exact m)

theorem batch_mem (v : ∀ i ∈ D, 1 < i) (m : A ∈ batch k D) :
    A ⊆ D ∧ A.card ≤ k ∧ IsCoveringSet A :=
  ⟨(batch_info v m).1,(batch_info v m).2.1,(batch_info v m).2.2.1⟩

theorem batch_empty (v : ∀ i ∈ D, 1 < i) : ¬(batch k D).Nonempty ↔ Dry k D := by
  constructor
  · intro l B s c w
    unfold batch at l
    exact l (Scalar.take_nonempty v s c w)
  · rintro h ⟨A,m⟩
    obtain ⟨s,c,w⟩ := batch_mem v m
    exact h A s c w

def key (A : Mask) := A.card :: A.sort (· ≤ ·)
def readOne (F : Collection) (h : F.Nonempty) :=
  ((F.image key).min' (image_nonempty.mpr h)).tail.toFinset

theorem readOne_info (h : F.Nonempty) :
    readOne F h ∈ F ∧ ∀ B ∈ F, (readOne F h).card ≤ B.card := by
  obtain ⟨A,m,w⟩ := mem_image.mp (min'_mem (F.image key) (image_nonempty.mpr h))
  have eq : readOne F h = A := by
    unfold readOne
    rw [←w]
    simp [key]
  rw [eq]
  refine ⟨m,fun B mb => ?_⟩
  have t := min'_le (F.image key) (key B) (mem_image_of_mem _ mb)
  rw [←w] at t
  by_contra! l
  apply t.not_gt
  unfold key
  exact List.cons_lt_cons_iff.mpr (Or.inl l)

theorem readOne_min (v : ∀ i ∈ D, 1 < i) (h : (batch k D).Nonempty)
    (s : A ⊆ D) (c : A.card ≤ k) (w : IsCoveringSet A) :
    (readOne (batch k D) h).card ≤ A.card := by
  exact (batch_info v (readOne_info h).1).2.2.2 A s c w

theorem readOne_critical (v : ∀ i ∈ D, 1 < i) (h : (batch k D).Nonempty) :
    IsIrreducibleCoveringSet (readOne (batch k D) h) := by
  obtain ⟨s,c,w⟩ := batch_mem v (readOne_info h).1
  refine ⟨w,fun A m t => ?_⟩
  exact (card_lt_card m).not_ge (readOne_min v h (m.1.trans s)
    ((card_le_card m.1).trans c) t)

end Erdos1189.Transport
