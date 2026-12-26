import Erdos1189.OneCover
import Erdos1189.Probe

/-! A bounded local procedure for obtaining one new short obstruction.
All covering tests use the proved separator transfer. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B U : Mask} {d k x p : ℕ} {P N F : Collection}

def Wins (k : ℕ) (A : Mask) :=
  (∀ a ∈ A, 1 < a) ∧ A.card ≤ k ∧
  Scalar.has k k A

instance (k A) : Decidable (Wins k A) := by unfold Wins; infer_instance

theorem wins_iff : Wins k A ↔ IsCoveringSet A ∧ A.card ≤ k := by
  constructor
  · rintro ⟨v,c,l⟩
    obtain ⟨B,s,_,h⟩ := (Scalar.has_iff v).mp l
    exact ⟨extend_cover h v s,c⟩
  · rintro ⟨h,c⟩
    exact ⟨h.1,c,(Scalar.has_iff h.1).mpr ⟨A,Subset.rfl,c,h⟩⟩

def removable (k : ℕ) (A : Mask) :=
  A.filter fun d => Wins k (A.erase d)

def lifts (k x : ℕ) (A : Mask) (d : ℕ) :=
  (Icc 2 x).filter fun p => p.Prime ∧ d*p ≤ x ∧ d*p ∉ A ∧ Wins k (shift A d (d*p))

def loose (k x : ℕ) (A : Mask) :=
  A.filter fun d => (lifts k x A d).Nonempty

def next (k x : ℕ) (A : Mask) : Option Mask :=
  if e : (removable k A).Nonempty then some (A.erase ((removable k A).min' e))
  else if m : (loose k x A).Nonempty then
    let d := (loose k x A).min' m
    let l := (mem_filter.mp (min'_mem _ m)).2
    some (shift A d (d*(lifts k x A d).min' l))
  else none

def slack (x : ℕ) (A : Mask) := ∑ a ∈ A, (x+1-a)

theorem stop_next (r : Represents k x F) (w : Winner k x A)
    (n : next k x A = none) : A ∈ basis F := by
  unfold next at n
  split at n
  · contradiction
  · rename_i h
    split at n
    · contradiction
    · rename_i m
      refine r.prime_test.mpr ⟨w,irreducible_iff_deletions.mpr ⟨w.1,fun d e c => ?_⟩,?_⟩
      · exact h ⟨d,mem_filter.mpr ⟨e,wins_iff.mpr ⟨c,(card_le_card (erase_subset _ _)).trans
          w.2.1⟩⟩⟩
      · intro d e p hp l t c
        have ob := (Nat.le_mul_of_pos_left p (zero_lt_one.trans (w.1.1 d e))).trans l
        exact m ⟨d,mem_filter.mpr ⟨e,p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,ob⟩,
          hp,l,t,wins_iff.mpr ⟨c,(shift_card e t).le.trans w.2.1⟩⟩⟩⟩

theorem next_ok (w : Winner k x A) (hit : next k x A = some B) :
    Winner k x B ∧ Leads B A ∧ slack x B < slack x A := by
  have eq (d : ℕ) (m : d ∈ A) :
      x+1-d + slack x (A.erase d) = slack x A :=
    add_sum_erase A (fun i => x+1-i) m
  unfold next at hit
  split at hit
  · rename_i e
    obtain ⟨m,win⟩ := mem_filter.mp (min'_mem _ e)
    have c := wins_iff.mp win
    rw [←Option.some.inj hit]
    refine ⟨⟨c.1,c.2,fun a ha => w.2.2 a (mem_of_mem_erase ha)⟩,sub_leads (erase_subset _ _),?_⟩
    rw [←eq _ m]
    exact Nat.lt_add_of_pos_left (Nat.sub_pos_of_lt (Nat.lt_succ_iff.mpr (w.2.2 _ m)))
  · split at hit
    · rename_i m
      let d := (loose k x A).min' m
      have g := mem_filter.mp (min'_mem _ m)
      let p := (lifts k x A d).min' g.2
      obtain ⟨_,hp,l,t,win⟩ := mem_filter.mp (min'_mem _ g.2)
      have c := wins_iff.mp win
      rw [←Option.some.inj hit]
      change Winner k x (shift A d (d*p)) ∧ Leads (shift A d (d*p)) A ∧
        slack x (shift A d (d*p)) < slack x A
      have z : d < d*p := by
        simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt (zero_lt_one.trans (w.1.1 _ g.1))
      refine ⟨⟨c.1,c.2,?_⟩,?_,?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl|u
        · exact l
        · exact w.2.2 a (mem_of_mem_erase u)
      · have r := shift_match (x:=d*p) (A:=shift A d (d*p)) (d:=d)
          (by simp [shift,z.ne]) (dvd_mul_right _ _)
        rwa [show shift (shift A d (d*p)) (d*p) d = A by
          rw [shift,shift,erase_insert (fun e => t (mem_of_mem_erase e)),insert_erase g.1]] at r
      · rw [←eq d g.1,shift,slack,sum_insert (fun e => t (mem_of_mem_erase e))]
        have less : x+1-d*p < x+1-d := by
          have h : d*p ≤ x := l
          omega
        exact Nat.add_lt_add_right less _
    · contradiction

def climb (k x : ℕ) : ℕ → Mask → Mask
  | 0,A => A
  | f+1,A =>
    match next k x A with
    | none => A
    | some B => climb k x f B

theorem climb_ok (r : Represents k x F) (w : Winner k x A) {f : ℕ}
    (fuel : slack x A ≤ f) : climb k x f A ∈ basis F ∧ Leads (climb k x f A) A := by
  induction f generalizing A with
  | zero =>
    have e : next k x A = none := by
      cases g : next k x A with
      | none => rfl
      | some B =>
        have := (next_ok w g).2.2
        omega
    exact ⟨stop_next r w e,sub_leads Subset.rfl⟩
  | succ f ih =>
    rw [climb]
    cases e : next k x A with
    | none => exact ⟨stop_next r w e,sub_leads Subset.rfl⟩
    | some B =>
      obtain ⟨win,g,lt⟩ := next_ok w e
      obtain ⟨m,a⟩ := ih win (by omega)
      exact ⟨m,a.trans g⟩

end Erdos1189.Transport
