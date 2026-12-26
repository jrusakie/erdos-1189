import Erdos1189.OrbitPrice
namespace Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}

/-! Optional extraction of marks after the rational optimization. A
conditioned value is a single contraction with local character weights. -/

def phase (U : Mask) (ξ : ℂ) (a : ℕ → ℕ) (i t : ℕ) := (base U ξ i ^ a i)^t

def angled (U : Mask) (ξ : ℂ) (a : ℕ → ℕ) (X : Device) : Machine ℂ (ℕ × ℕ) where
  state := X.state
  first j := (X.first j : ℂ)
  last j := (X.last j : ℂ)
  turn i s := Matrix.of fun j l => (X.turn i s j l : ℂ) * phase U ξ a i s.2

def evaluate (u : List ℕ) (ξ : ℂ) (X : Device) (S : Mask) (a : ℕ → ℕ) :=
  Register.score (Register.fold (angled u.toFinset ξ a X) (fun i (_ : ℕ) => digit i)
    (fun _ s t => (s,t))) u (bits S)

theorem angle_read (d : u.Nodup) (U : Mask) (ξ : ℂ) (a : ℕ → ℕ) (X : Device)
    (S : Mask) (e : Index) (j : X.state) :
    Register.read (angled U ξ a X) (Indicator.letter S e) u j =
      ((Register.read X (Indicator.letter S e) u j : ℚ) : ℂ) *
      ∏ i ∈ u.toFinset, phase U ξ a i (e i) := by
  induction u generalizing j with
  | nil => simp [Register.read,angled]
  | cons i u ih =>
    obtain ⟨z,t⟩ := List.nodup_cons.mp d
    let l := Indicator.letter S e
    change (∑ k : X.state, ((X.turn i (l i) j k : ℂ) * phase U ξ a i (e i)) *
      Register.read (angled U ξ a X) l u k) =
        ((∑ k, X.turn i (l i) j k * Register.read X l u k : ℚ) : ℂ) * _
    rw [List.toFinset_cons,prod_insert (by simpa using z),Rat.cast_sum,sum_mul]
    apply sum_congr rfl
    intro k _
    unfold l
    rw [Rat.cast_mul,ih t]
    ring

theorem angle_score (d : u.Nodup) (ξ : ℂ) (a : ℕ → ℕ) (X : Device) (S : Mask) (e : Index) :
    Register.score (angled u.toFinset ξ a X) u (Indicator.letter S e) =
      (value X u S e : ℂ) * amp u.toFinset ξ a e := by
  let l := Indicator.letter S e
  change (∑ k : X.state, (X.first k : ℂ) * Register.read (angled u.toFinset ξ a X) l u k) =
    ((∑ k, X.first k * Register.read X l u k : ℚ) : ℂ) * _
  rw [Rat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro k _
  unfold l
  rw [Rat.cast_mul,angle_read d,mul_assoc]
  rfl

theorem evaluation (d : u.Nodup) (ξ : ℂ) (X : Device) (S : Mask) (a : ℕ → ℕ) :
    evaluate u ξ X S a = view u ξ X S a := by
  rw [evaluate,fold_score _ _ _ _ d,view]
  exact sum_congr rfl fun e _ => angle_score d ξ a X S e

end
end Erdos1189.Orbit
