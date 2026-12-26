import Erdos1189.DcForce
import Erdos1189.DcKeys

/-! The intended marker words, one assigned to each type.
Every avoiding word switches on some type. -/
namespace Erdos1189.Dense.Dc
open Finset
open scoped Classical
noncomputable section

def Binary (S : Scope) (x : Word) : Prop := ∃ a < 2, ∀ p ∈ S, x p = a

theorem cycle_binary {S : Scope} (len : 2 ≤ S.card) (size : ∀ p ∈ S, 2 ≤ p) :
    Forces (cycleStock S) (Binary S) := by
  have pos : 0 < S.card := by omega
  have unary : Forces (∑ p ∈ S, block {p} (p-2)) (fun x => ∀ p ∈ S, x p < 2) :=
    Forces.sum (C:=fun p x => x p < 2) (fun p hp => unary_below _ _ (by have := size p hp; omega))
  have pairs : Forces (∑ j ∈ range S.card, block {bead S j,bead S (j+1)} 1)
      (fun x => ∀ j ∈ range S.card, x (bead S j) = 1 → x (bead S (j+1)) ∉ ({0} : Scope)) :=
    Forces.sum (C:=fun j x => x (bead S j) = 1 → x (bead S (j+1)) ∉ ({0} : Scope))
      (fun j hj => deny_pair (bead_diff len (mem_range.mp hj)) 1 {0} (by simp))
  refine (unary.both pairs).imp ?_
  rintro x _ ⟨lo,pair⟩
  have step (j : ℕ) (hj : j < S.card) : x (bead S j) ≤ x (bead S (j+1)) := by
    have := lo _ (bead_mem pos j)
    have a : x (bead S j) = 1 → x (bead S (j+1)) ≠ 0 := by
      simpa using pair j (mem_range.mpr hj)
    omega
  have mono (j k : ℕ) (jk : j ≤ k) (kc : k ≤ S.card) : x (bead S j) ≤ x (bead S k) := by
    induction k with
    | zero => rw [Nat.eq_zero_of_le_zero jk]
    | succ k ih =>
      rcases eq_or_lt_of_le jk with eq|lt
      · rw [eq]
      exact (ih (by omega) (by omega)).trans (step _ kc)
  refine ⟨x (bead S 0),lo _ (bead_mem pos 0),?_⟩
  intro p hp
  obtain ⟨j,hj,rfl⟩ := bead_onto hp
  have top := mono j S.card hj.le le_rfl
  rw [bead_end pos] at top
  exact le_antisymm top (mono 0 j (Nat.zero_le _) hj.le)

namespace Data
variable (t : Data)

def bits := box (range t.l) (fun _ => range 2)
def sign (u : Word) (p : ℕ) := u (t.cycleIndex p)

variable {t} {v : BandSet}

theorem Sound.binary (h : t.Sound) :
    Forces t.circuits (fun x => ∃ u ∈ t.bits, Match t.M x (t.sign u)) := by
  have a : Forces t.circuits (fun x => ∀ i ∈ range t.l, Binary (t.f i) x) :=
    Forces.sum (C:=fun i => Binary (t.f i)) (fun i hi =>
      cycle_binary ((by decide : 2 ≤ 3).trans (h.cycles.1 i (mem_range.mp hi)))
        fun p hp => h.marker_size p (cycle_sub (mem_range.mp hi) hp))
  refine a.imp ?_
  intro x _ ax
  unfold Binary at ax
  choose! u hu eq using ax
  refine ⟨cutWord (range t.l) u,cutWord_mem fun i hi => mem_range.mpr (hu i hi),?_⟩
  intro p hp
  obtain ⟨i,hi,m⟩ := mem_M.mp hp
  have e : t.cycleIndex p = i := h.glue_eq hi m (fun j _ => j)
  rw [sign,e,cutWord_on _ _ _ (mem_range.mpr hi)]
  exact eq i (mem_range.mpr hi) p m

theorem Sound.gate_mark (h : t.Sound) (hv : v ∈ t.V) (w : Word) :
    Forces (block (insert (t.G v) t.M) (t.G v - 1))
      (fun x => Match t.M x w → x (t.G v) = 0) := by
  let y (a : ℕ) := Function.update w (t.G v) a
  refine (cover_points _ (Ico 1 (t.G v)) y (n:=t.G v-1) (by simp)).imp ?_
  intro x valid avoid eq
  by_contra n
  apply avoid (x (t.G v)) (mem_Ico.mpr ⟨by omega,valid _ (h.gate_pos hv)⟩)
  intro p hp
  rcases mem_insert.mp hp with rfl|m
  · simp [y]
  by_cases a : p = t.G v
  · simp [y,a]
  simpa [y,a] using eq p m

theorem Sound.marker_plan (h : t.Sound) :
    ∃ f : BandSet → Word, Forces (t.circuits + t.markerOnly + t.gates)
      (fun x => ∃ v ∈ t.V, Match t.M x (f v) ∧ x (t.G v) = 0) := by
  have bitsCard : t.bits.card = 2^t.l := by simp [bits]
  obtain ⟨B,sub,sz⟩ := exists_subset_card_eq (show t.V.card ≤ t.bits.card by rw [bitsCard]; exact h.ample)
  obtain ⟨name,_,all⟩ := pair_surj t.V B sz.symm
  let f (v : BandSet) := t.sign (name v)
  have size : (t.bits \ B).card ≤ 2^t.l - t.V.card := by
    rw [card_sdiff_of_subset sub,bitsCard,sz]
  have pure := cover_points t.M (t.bits \ B) t.sign size
  have gates : Forces t.gates (fun x => ∀ v ∈ t.V, Match t.M x (f v) → x (t.G v) = 0) :=
    Forces.sum (C:=fun v x => Match t.M x (f v) → x (t.G v) = 0)
      fun v hv => h.gate_mark hv (f v)
  refine ⟨f,((h.binary.both pure).both gates).imp ?_⟩
  rintro x _ ⟨⟨⟨u,hu,eq⟩,avoid⟩,go⟩
  have mem : u ∈ B := by_contra fun n => avoid _ (mem_sdiff.mpr ⟨hu,n⟩) eq
  obtain ⟨v,hv,rfl⟩ := all u mem
  exact ⟨v,hv,eq,go v hv eq⟩

end Data
end
end Erdos1189.Dense.Dc
