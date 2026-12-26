import Erdos1189.SignalSlice
namespace Erdos1189.Indicator
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}
open Tape
variable {F G : ℕ → Index → ℚ}

/-! A purely rational affine test in three families of arrays.
Its value is determined even though the arrays need not be unique. -/

def signal (S : Mask) (k : ℕ) (F : ℕ → Index → ℚ) (e : Index) :=
  if e.support ⊆ S then ∑ j ∈ levels k k, F j e else 0

def left (u : List ℕ) (S : Mask) (k : ℕ) (F : ℕ → Index → ℚ) :=
  (∀ j ∈ levels k k, ∀ e ∈ boxAt u (k+1), e.support ⊆ S →
    error u.toFinset j e * F j e = 0) ∧
  ∀ b ∈ boxAt u k, ∑ e ∈ after u b, signal S k F e = 0

def debt (r : ℕ) (w : Index → ℚ) (a : ℚ) (e : Index) :=
  (if e = 0 then 1-a else 0) - amountDue r w e

def right (u : List ℕ) (S : Mask) (k r : ℕ) (w : Index → ℚ) (G : ℕ → Index → ℚ) (a : ℚ) :=
  ∀ j ∈ levels k r, ∀ e ∈ boxAt u (r+1), e.support ⊆ S →
    debt r w a e = error u.toFinset j e * G j e

def checked (u : List ℕ) (S : Mask) (k r : ℕ)
    (F : ℕ → Index → ℚ) (w : Index → ℚ) (G : ℕ → Index → ℚ) :=
  left u S k F ∧ right u S k r w G (signal S k F 0)

theorem left_ok (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (s : S ⊆ u.toFinset) (t : S.card ≤ k) (p : left u S k F) :
    relation S k k (signal S k F) := by
  apply (forward_iff d s _).mp p.2
  intro e b h
  rw [signal]
  split
  next y =>
    apply sum_eq_zero
    intro j n
    exact (mul_eq_zero.mp (p.1 j n e b y)).resolve_left
      (fun z => h ((index_iff d v s t b).mpr ⟨y,j,n,z⟩))
  rfl

theorem right_ok (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (s : S ⊆ u.toFinset) (t : S.card ≤ k) (p : right u S k r w G a) :
    paid S k r w (1-a) := by
  intro e h
  have b := rectangle d s h
  obtain ⟨y,j,n,z⟩ := (index_iff d v s t b).mp h
  have q := p j n e b y
  rw [z,zero_mul,debt,sub_eq_zero] at q
  exact q.symm

theorem sound (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i)
    (s : S ⊆ u.toFinset) (t : S.card ≤ k) (p : checked u S k r F w G) :
    signal S k F 0 = bit S :=
  correct (fun i h => v i (s h)) t
    (r:=r) (w:=w) ⟨left_ok d v s t p.1,right_ok d v s t p.2⟩

end
end Erdos1189.Indicator
