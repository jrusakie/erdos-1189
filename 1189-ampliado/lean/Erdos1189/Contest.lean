import Erdos1189.Recover

/-! Resolve a contested label by deleting it from one of the two allowed
pools. Each branch reduces their intersection. There is no Cartesian
product of placements, supports or assignment functions. -/
namespace Erdos1189.Grid.Scalar
open Finset
variable {H G U V A B : Mask} {k a b d : ℕ}

def compatible (H G U V : Mask) (a b : ℕ) :=
  ∃ A ⊆ U, ∃ B ⊆ V, A.card ≤ a ∧ B.card ≤ b ∧ Possible H A ∧ Possible G B ∧ Disjoint A B

theorem compatible.split :
    compatible H G U V a b ↔
      compatible H G (U.erase d) V a b ∨ compatible H G U (V.erase d) a b := by
  constructor
  · rintro ⟨A,s,B,t,i,j,q,w,p⟩
    by_cases m : d ∈ A
    · exact Or.inr ⟨A,s,B,subset_erase.mpr ⟨t,disjoint_left.mp p m⟩,i,j,q,w,p⟩
    · exact Or.inl ⟨A,subset_erase.mpr ⟨s,m⟩,B,t,i,j,q,w,p⟩
  · rintro (⟨A,s,B,t,z⟩|⟨A,s,B,t,z⟩)
    · exact ⟨A,s.trans (erase_subset _ _),B,t,z⟩
    · exact ⟨A,s,B,t.trans (erase_subset _ _),z⟩

theorem compatible.localTests (h : compatible H G U V a b) :
    localTest H U a ∧ localTest G V b := by
  obtain ⟨A,s,B,t,i,j,q,w,_⟩ := h
  exact ⟨local_iff.mpr ⟨A,s,i,q⟩,local_iff.mpr ⟨B,t,j,w⟩⟩

theorem no_clash (h : localTest H U a ∧ localTest G V b) (e : ¬(clash H G U V a b).Nonempty) :
    compatible H G U V a b := by
  obtain ⟨s,i,q⟩ := locate_ok h.1
  obtain ⟨t,j,w⟩ := locate_ok h.2
  exact ⟨_,s,_,t,i,j,q,w,disjoint_left.mpr fun d m n => e ⟨d,mem_inter.mpr ⟨m,n⟩⟩⟩

def contest (H G : Mask) (a b : ℕ) : ℕ → Mask → Mask → ℕ × Bool
  | 0,_,_ => (0,false)
  | f+1,U,V =>
    if localTest H U a ∧ localTest G V b then
      if h : (clash H G U V a b).Nonempty then
        let d := (clash H G U V a b).min' h
        let l := contest H G a b f (U.erase d) V
        let r := contest H G a b f U (V.erase d)
        (l.1+r.1+1, l.2 || r.2)
      else (1,true)
    else (1,false)

theorem contest_bound (H G U V : Mask) (a b f : ℕ) :
    (contest H G a b f U V).1 < 2^f := by
  induction f generalizing U V with
  | zero => simp [contest]
  | succ f ih =>
    rw [contest,pow_succ]
    have p : 0 < 2^f := Nat.pow_pos (by decide)
    split
    · split
      · rename_i h
        let d := (clash H G U V a b).min' h
        have l := ih (U.erase d) V
        have r := ih U (V.erase d)
        change (contest H G a b f (U.erase d) V).1 + (contest H G a b f U (V.erase d)).1 + 1 < _
        omega
      · dsimp; omega
    · dsimp; omega

theorem contest_ok {f : ℕ} (size : (U ∩ V).card < f) :
    (contest H G a b f U V).2 = true ↔ compatible H G U V a b := by
  induction f generalizing U V with
  | zero => omega
  | succ f ih =>
    rw [contest]
    split
    · rename_i ok
      split
      · rename_i h
        let d := (clash H G U V a b).min' h
        have m : d ∈ U ∩ V := clash_sub ok.1 ok.2 (min'_mem _ _)
        have sl : (U.erase d ∩ V).card < f := by
          have e : U.erase d ∩ V = (U ∩ V).erase d := by ext; simp
          rw [e]
          exact lt_of_lt_of_le (card_erase_lt_of_mem m) (Nat.le_of_lt_succ size)
        have sr : (U ∩ V.erase d).card < f := by
          have e : U ∩ V.erase d = (U ∩ V).erase d := by ext; simp [and_left_comm]
          rw [e]
          exact lt_of_lt_of_le (card_erase_lt_of_mem m) (Nat.le_of_lt_succ size)
        dsimp only
        rw [Bool.or_eq_true,ih sl,ih sr]
        exact compatible.split.symm
      · exact iff_of_true rfl (no_clash ok ‹_›)
    · rename_i no
      exact iff_of_false (by decide) (fun h => no h.localTests)

def duet (H G I : Mask) (a b : ℕ) := (contest H G a b (I.card+1) I I).2

theorem duet_iff :
    duet H G U a b = true ↔ compatible H G U U a b :=
  contest_ok (by simp)

end Erdos1189.Grid.Scalar
