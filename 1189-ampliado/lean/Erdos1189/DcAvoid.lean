import Erdos1189.DcSpill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local induction on the fraction of satisfying assignments. -/
namespace Erdos1189.Dense.Dc.Test
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} (b : Test ι)

def countR (T : Scope) : ℝ := (b.ok T).card

structure Budget (w : ι → ℝ) : Prop where
  free : ∀ p ∈ b.X, (b.A p).Nonempty
  inside : ∀ i ∈ b.I, b.u i ⊆ b.X
  nonempty : ∀ i ∈ b.I, (b.u i).Nonempty
  pos : ∀ i ∈ b.I, 0 ≤ w i
  unit : ∀ i ∈ b.I, (2:ℝ)^(b.u i).card * (b.L i).card ≤
    w i * ((box (b.u i) b.A).card : ℝ)
  load : ∀ p ∈ b.X, (∑ i ∈ b.I.filter (fun i => p ∈ b.u i), w i) ≤ 1

variable {b} {w : ι → ℝ} {T : Scope} {p : ℕ} {i : ι}

theorem countR_nonneg (b : Test ι) (T : Scope) : 0 ≤ b.countR T := Nat.cast_nonneg _

def Drop (b : Test ι) (T : Scope) := ∀ S ⊆ T, ∀ q ∈ S, b.countR (S.erase q) ≤ 2 * b.countR S

theorem many_drop (ind : b.Drop T) (U : Scope) :
    b.countR (T \ U) ≤ 2^U.card * b.countR T := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    have e : T \ insert a U = (T \ U).erase a := by
      ext q
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto
    rw [e,card_insert_of_notMem ha,pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by norm_num))
    by_cases h : a ∈ T \ U
    · exact ind _ sdiff_subset _ h
    rw [erase_eq_of_notMem h]
    linarith [countR_nonneg b (T \ U)]

theorem row_bound (hw : b.Budget w) (ind : b.Drop T)
    (hp : p ∉ T) (hi : i ∈ b.I) (hu : p ∈ b.u i) :
    2 * ((b.fail T i).card : ℝ) ≤ w i * b.countR T := by
  let Z : ℝ := (box (b.u i) b.A).card
  have pos : 0 < Z := by
    exact Nat.cast_pos.mpr (card_pos.mpr (box_nonempty fun q hq => hw.free _ (hw.inside _ hi hq)))
  have ht : T \ (b.u i).erase p = T \ b.u i := by
    ext q
    simp only [mem_sdiff, mem_erase]
    constructor
    · rintro ⟨hq,h⟩
      exact ⟨hq,fun k => h ⟨fun e => hp (e ▸ hq),k⟩⟩
    exact fun h => ⟨h.1,fun k => h.2 k.2⟩
  have a := many_drop ind ((b.u i).erase p)
  rw [ht] at a
  have z : ((b.fail T i).card : ℝ) * Z ≤ (b.L i).card * b.countR (T \ b.u i) := by
    unfold Z countR
    exact_mod_cast loss (hw.inside i hi) T
  have ec : 2 * (2:ℝ)^((b.u i).erase p).card = 2^(b.u i).card := by
    rw [← pow_succ',card_erase_add_one hu]
  apply (mul_le_mul_iff_left₀ pos).mp
  calc
    _ = 2 * (((b.fail T i).card : ℝ) * Z) := by ring
    _ ≤ 2 * ((b.L i).card * b.countR (T \ b.u i)) :=
      mul_le_mul_of_nonneg_left z (by norm_num)
    _ ≤ 2 * ((b.L i).card * (2^((b.u i).erase p).card * b.countR T)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)) (by norm_num)
    _ = ((2 * (2:ℝ)^((b.u i).erase p).card) * (b.L i).card) * b.countR T := by ring
    _ ≤ _ := by
      rw [ec,mul_right_comm (w i)]
      exact mul_le_mul_of_nonneg_right (hw.unit _ hi) (countR_nonneg _ _)

theorem one_step (hw : b.Budget w) (ind : b.Drop T)
    (hp : p ∉ T) (hx : p ∈ b.X) :
    b.countR T ≤ 2 * b.countR (insert p T) := by
  let D := b.I.filter fun i => p ∈ b.u i
  have ha : b.countR T ≤ b.countR (insert p T) + ∑ i ∈ D, ((b.fail T i).card : ℝ) := by
    unfold countR
    exact_mod_cast loss_sum T p b
  have hb : 2 * (∑ i ∈ D, ((b.fail T i).card : ℝ)) ≤ b.countR T := by
    rw [mul_sum]
    calc
      _ ≤ ∑ i ∈ D, w i * b.countR T :=
        sum_le_sum fun i hi => row_bound hw ind hp (mem_filter.mp hi).1 (mem_filter.mp hi).2
      _ ≤ _ := by
        rw [←sum_mul]
        exact mul_le_of_le_one_left (countR_nonneg _ _) (hw.load _ hx)
  linarith

theorem all_steps (hw : b.Budget w) (hT : T ⊆ b.X) :
    ∀ q ∈ T, b.countR (T.erase q) ≤ 2 * b.countR T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro q hq
    have ind : b.Drop (T.erase q) := by
      intro S hS
      have sub : S ⊆ T := hS.trans (erase_subset _ _)
      exact ih S (ssubset_iff_of_subset sub |>.2
        ⟨q,hq,fun m => notMem_erase _ _ (hS m)⟩) (sub.trans hT)
    simpa [insert_erase hq] using one_step hw ind (notMem_erase q T) (hT hq)

theorem simultaneous (hw : b.Budget w) :
    ∃ x ∈ box b.X b.A, ∀ i ∈ b.I, EmptyAt (b.u i) (b.L i) x := by
  have empty : b.ok ∅ = box b.X b.A := by
    refine filter_true_of_mem fun x _ i hi sub => ?_
    obtain ⟨p,hp⟩ := hw.nonempty _ hi
    exact False.elim (notMem_empty _ (sub hp))
  have pos : 0 < b.countR ∅ := by
    rw [countR,empty]
    exact Nat.cast_pos.mpr (card_pos.mpr (box_nonempty hw.free))
  have ind : b.Drop b.X := fun _ h => all_steps hw h
  have a := many_drop ind b.X
  rw [sdiff_self] at a
  have pos' : 0 < b.countR b.X := by
    by_contra! h
    exact not_lt_of_ge (a.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)) pos
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp pos')
  exact ⟨x,(mem_ok.mp hx).1,fun i hi => (mem_ok.mp hx).2 i hi (hw.inside i hi)⟩

end
end Erdos1189.Dense.Dc.Test
