import Erdos1189.DigitTest

/-! States after a given number of binary columns. The width is
bounded independently of the multiplicities and of the target k. -/
namespace Erdos1189.Transport.Digits
open Finset Grid
variable {V S T U : Mask} {k d t : ℕ} {R Q : Needs} {n a b : Counts}

abbrev Node := Counts × Needs × Needs × ℕ
def child (S T : Mask) (z : Node) : Node :=
  (rest S T z.1,nextQ S z.2.1,nextQ T z.2.2.1,(z.2.2.2-S.card)/2)

inductive Reached (V : Mask) (z : Node) : ℕ → Node → Prop
  | start : Reached V z 0 z
  | step {j y S T} (prev : Reached V z j y) (s : S ⊆ V) (t : T ⊆ V)
      (g : valid V y.1 y.2.2.2 S T) : Reached V z (j+1) (child S T y)

def down : ℕ → ℕ → ℕ
  | 0,v => v
  | t+1,v => down t v / 2
def up : ℕ → ℕ → ℕ
  | 0,v => v
  | t+1,v => (up t v + 1)/2

def nearQ (V : Mask) (j : ℕ) (Q W : Needs) :=
  ∃ f : Need → ℕ, (∀ q ∈ Q, f q ≤ up j q.2 ∧ up j q.2 ≤ f q + V.card) ∧
    W = Q.image (fun q => (q.1,f q))

theorem near_start (V : Mask) (Q : Needs) : nearQ V 0 Q Q := by
  refine ⟨Prod.snd,fun _ _ => ⟨le_rfl,Nat.le_add_right _ _⟩,?_⟩
  simp

theorem near_next {W : Needs} (s : S ⊆ V) (g : nearQ V t Q W) :
    nearQ V (t+1) Q (nextQ S W) := by
  obtain ⟨f,w,rfl⟩ := g
  refine ⟨fun q => (f q - (S ∩ q.1).card + 1)/2,?_,?_⟩
  · intro q m
    have := w q m
    have l := card_le_card (show S ∩ q.1 ⊆ V from inter_subset_left.trans s)
    simp only [up]
    omega
  · rw [nextQ,image_image]
    rfl

def zoneOf (V : Mask) (j : ℕ) (z y : Node) :=
  (∀ i, y.1 i ≤ down j (z.1 i) ∧ down j (z.1 i) ≤ y.1 i + bit V i) ∧
  nearQ V j z.2.1 y.2.1 ∧ nearQ V j z.2.2.1 y.2.2.1 ∧
  y.2.2.2 ≤ down j z.2.2.2 ∧ down j z.2.2.2 ≤ y.2.2.2 + V.card

theorem Reached.bounds {z y : Node} (r : Reached V z t y) : zoneOf V t z y := by
  induction r with
  | start =>
    exact ⟨fun _ => ⟨le_rfl,Nat.le_add_right _ _⟩,near_start V _,near_start V _,
      le_rfl,Nat.le_add_right _ _⟩
  | @step j y S T _ s t g ih =>
    obtain ⟨a,b,c,p,u⟩ := ih
    refine ⟨?_,near_next s b,near_next t c,?_⟩
    · intro i
      have z := a i
      simp only [child,down]
      by_cases m : i ∈ V
      · have v := g.1 i m
        simp only [bit,m,ite_true] at z ⊢
        have j : bit S i ≤ 1 := by unfold bit; split <;> omega
        have l : bit T i ≤ 1 := by unfold bit; split <;> omega
        omega
      · simp only [rest,bit,m,mt (@s i) m,mt (@t i) m,ite_false] at z ⊢
        omega
    · have h := g.2
      have v := card_le_card s
      simp only [child,down]
      omega

end Erdos1189.Transport.Digits
