import Erdos1189.RotationLetters
namespace Erdos1189.Rotation
open Finset Erdos1189.Register Erdos1189.Grid
open Erdos1189.Orbit
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A : Finset ℕ} {a z g : ℕ → ℕ}
    {F : Machine K ℕ → Machine K ℕ} {M N : Machine K ℕ}

/-! Each step uses one product, one relabelling and one compression.
No phase, division in the coefficient field, or expansion over points. -/

def addTo (g a : ℕ → ℕ) (n i : ℕ) := a i + g i * n

def rotate (g : ℕ → ℕ) (n i t : ℕ) :=
  if t = 0 then 0 else (t - 1 + g i * n) % i + 1

theorem rotated (M : Machine K ℕ) (g a : ℕ → ℕ) (n : ℕ) :
    evalAt (reletter M (rotate g n)) u S a = evalAt M u S (addTo g a n) := by
  rw [evalAt,reletter_score,evalAt]
  congr 1
  funext i
  by_cases b : i ∈ S <;> simp [encode,rotate,addTo,b,Nat.mod_add_mod]

def double (F : Machine K ℕ → Machine K ℕ) (M : Machine K ℕ) (g : ℕ → ℕ) :
    ℕ → Machine K ℕ
  | 0 => M
  | n+1 =>
    let B := double F M g n
    F (times B (reletter B (rotate g (2^n))))

theorem two_runs (a : ℕ → ℕ) (g : ℕ → ℕ) (h t : ℕ) :
    addTo g (addTo g a h) t = addTo g a (h+t) := by
  funext i
  simp [addTo,add_assoc,Nat.mul_add]

theorem intervals (P : ℕ → Prop) (h m : ℕ) :
    ((∀ j < m, P (h+j)) ∧ ∀ j < m, P (h+m+j)) ↔ ∀ j < m*2, P (h+j) := by
  constructor
  · rintro ⟨l,r⟩ j b
    by_cases v : j < m
    · exact l _ v
    simpa only [show h+m+(j-m) = h+j by omega] using r (j-m) (by omega)
  intro z
  exact ⟨fun _ m => z _ (by omega),fun j t => by simpa [add_assoc] using z (m+j) (by omega)⟩

theorem block (f : faithful u k F) (s : S ⊆ u.toFinset) (b : S.card ≤ k)
    (P : ℕ → Prop) (q : ∀ h, evalAt M u S (addTo g a h) = showBit K (P h)) (n h : ℕ) :
    evalAt (double F M g n) u S (addTo g a h) = showBit K (∀ t < 2^n, P (h+t)) := by
  induction n generalizing h with
  | zero =>
    rw [double,q,pow_zero]
    simp
  | succ n ih =>
    rw [double,f _ _ _ s b,evalAt,times_score]
    change evalAt _ _ _ _ * evalAt _ _ _ _ = _
    rw [rotated,two_runs,ih,ih,and_bit,intervals,pow_succ]

theorem doubled (f : faithful u k F) (s : S ⊆ u.toFinset) (b : S.card ≤ k)
    (P : ℕ → Prop) (q : ∀ h, evalAt M u S (addTo g a h) = showBit K (P h)) (n : ℕ) :
    evalAt (double F M g n) u S a = showBit K (∀ t < 2^n, P t) := by
  have z : addTo g a 0 = a := by ext; simp [addTo]
  simpa only [z,zero_add] using block f s b P q n 0

def levels (p : ℕ) := Nat.log 2 (p-1) + 1

theorem covers_power (p : ℕ) : p ≤ 2^levels p := by
  have h : p-1 < 2 ^ levels p := Nat.lt_pow_succ_log_self (by decide) _
  omega

end
end Erdos1189.Rotation
