import Erdos1189.DcPrivate
import Erdos1189.DcDigits

/-! The shared large bands in the covering placement. Each digit rules
out a consecutive interval of the letters above the allowance. -/
namespace Erdos1189.Dense.Dc.Data
open Finset
open scoped Classical
noncomputable section

variable (t : Data)

def edgeOf (p j : ℕ) := t.Dp p + ∑ k ∈ range j, t.digitQuota p k
def Names (i : ℕ) (u x : Word) : Prop := ∀ j < t.J, x (t.B i j) = u j
def SharedGoal (i : ℕ) (x : Word) : Prop :=
  t.ShortDigits i x → ∃ p ∈ t.F i, x p < t.Dp p
def ControlGoal (x : Word) : Prop :=
  ∀ v ∈ t.V, x (t.G v) = 0 →
    (∀ p ∈ t.E v, x p = 0) ∧ (∃ S ∈ prefixes t.F v, ∀ p ∈ S, x p < t.d v p)

variable {t} {i p j : ℕ}

theorem Sound.digit_can (h : t.Sound) (hi : i ∈ t.large t.bands)
    (hp : p ∈ t.F i) (hj : j < t.J) (a : ℕ) :
    Forces (block {t.B i j,p} (t.digitQuota p j))
      (fun x => x (t.B i j) = a → x p < t.edgeOf p (j+1) → x p < t.edgeOf p j) := by
  have ne : t.B i j ≠ p := h.prime_ne (k:=.digit i j) ⟨hi,hj⟩
    (prime_mem (leaf_mem (large_mem.mp hi).1 hp))
  have eq : t.edgeOf p (j+1) - t.edgeOf p j = t.digitQuota p j := by
    simp [edgeOf,sum_range_succ,←add_assoc]
  have step := deny_slice ne a (t.edgeOf p j) (t.edgeOf p (j+1))
  rwa [eq] at step

theorem Sound.spoke_can (h : t.Sound) (hi : i ∈ t.large t.bands)
    (hp : p ∈ t.F i) (u : Word) :
    Forces (∑ j ∈ range t.J, block {t.B i j,p} (t.digitQuota p j))
      (fun x => t.Names i u x → x p < t.Dp p) := by
  let rule (j : ℕ) (x : Word) :=
    x (t.B i j) = u j → x p < t.edgeOf p (j+1) → x p < t.edgeOf p j
  have a : Forces (∑ j ∈ range t.J, block {t.B i j,p} (t.digitQuota p j))
      (fun x => ∀ j ∈ range t.J, rule j x) :=
    Forces.sum (C:=rule) fun j hj => h.digit_can hi hp (mem_range.mp hj) (u j)
  refine a.imp ?_
  intro x vx hx name
  have step (k : ℕ) (hk : k ≤ t.J) : x p < t.edgeOf p k → x p < t.Dp p := by
    induction k with
    | zero => simp [edgeOf]
    | succ k ih => exact fun m => ih (by omega) (hx k (mem_range.mpr hk) (name _ hk) m)
  have last : t.edgeOf p t.J = p := by
    rw [edgeOf,h.digit_sum,Nat.add_sub_of_le (h.allow_lt hi hp).le]
  apply step t.J le_rfl
  rw [last]
  have zp := h.prime_size p (prime_mem (leaf_mem (large_mem.mp hi).1 hp))
  exact vx p (by omega)

theorem Sound.shared_can (h : t.Sound) (hi : i ∈ t.large t.bands) :
    Forces (t.sharedStock i) (t.SharedGoal i) := by
  let Z := box (range t.J) (fun _ => range (t.m i))
  have eq : (t.F i).card = Z.card := by simpa [Z] using (h.large_size i hi).1
  obtain ⟨u,_,sur⟩ := pair_surj _ _ eq
  have all : Forces (t.sharedStock i) (fun x => ∀ p ∈ t.F i, t.Names i (u p) x → x p < t.Dp p) :=
    Forces.sum (C:=fun p x => t.Names i (u p) x → x p < t.Dp p)
      fun p hp => h.spoke_can hi hp (u p)
  refine all.imp ?_
  intro x _ a short
  let code := cutWord (range t.J) (fun j => x (t.B i j))
  have mem : code ∈ Z := cutWord_mem fun _ hj => mem_range.mpr (short _ (mem_range.mp hj))
  obtain ⟨p,hp,e⟩ := sur code mem
  refine ⟨p,hp,a _ hp ?_⟩
  intro j hj
  rw [e]
  exact (cutWord_on (range t.J) (fun k => x (t.B i k)) _ (mem_range.mpr hj)).symm

theorem Sound.wire_can (h : t.Sound) : Forces t.wireStock t.ControlGoal := by
  have own : Forces (∑ v ∈ t.V, t.controls v)
      (fun x => ∀ v ∈ t.V, t.LocalGoal v x) :=
    Forces.sum (C:=t.LocalGoal) fun _ hv => h.own_can hv
  have shared : Forces (∑ i ∈ t.large t.bands, t.sharedStock i)
      (fun x => ∀ i ∈ t.large t.bands, t.SharedGoal i x) :=
    Forces.sum (C:=t.SharedGoal) fun _ hi => h.shared_can hi
  refine (own.both shared).imp ?_
  rintro x _ ⟨a,b⟩ v hv e
  obtain ⟨sm,lg,ex,narrow⟩ := a _ hv e
  refine ⟨ex,?_⟩
  have pick (i : ℕ) (hi : i ∈ v) : ∃ p ∈ t.F i, x p < t.d v p := by
    rcases le_or_gt i (200*t.D) with k|k
    · exact sm i (small_mem.mpr ⟨hi,k⟩)
    have big := large_mem.mpr ⟨hi,k⟩
    obtain ⟨p,hp,lt⟩ := b i (large_band hv big) (lg _ big)
    exact ⟨p,hp,narrow i big p hp lt⟩
  choose! u hu he using pick
  refine ⟨v.image u,h.assemble v hv u hu,?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  exact he i hi

end
end Erdos1189.Dense.Dc.Data
