import Erdos1189.Repairs

namespace Erdos1189.Fusion
open Finset Grid Transport
variable {a b c : Atom} {A B C : Demand} {U : Mask} {d e r s t z j : ℕ}

theorem prime_bridge (l : 1 < d) (he : 0 < e) (v : d ∣ e) (n : d ≠ e) :
    ∃ r ∈ Ico 2 e, d ∣ r ∧ r ∣ e ∧ (e / r).Prime := by
  obtain ⟨q,g⟩ := v
  have nq : q ≠ 1 := by intro h; rw [h,mul_one] at g; exact n g.symm
  obtain ⟨p,hp,u,eq⟩ := Nat.exists_prime_and_dvd nq
  have ee : e = (d*u)*p := by rw [g,eq,mul_comm p,mul_assoc]
  have pos : 0 < d*u := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    rw [this,zero_mul] at ee
    omega
  have dv : d ∣ d*u := dvd_mul_right _ _
  have small := Nat.le_of_dvd pos dv
  have lt : d*u < e := by
    have z := Nat.mul_lt_mul_of_pos_left hp.one_lt pos
    rwa [mul_one,←ee] at z
  exact ⟨_,mem_Ico.mpr ⟨show 2 ≤ d*u by omega,lt⟩,dv,⟨p,ee⟩,
    by rw [ee,Nat.mul_div_cancel_left _ pos]; exact hp⟩

theorem sub_eq (h : Sub a b) (p : a.2 < a.1) (q : b.2 < b.1)
    (e : b.1 = a.1) : a = b := by
  have eq := h.2
  rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : a.2 < b.1),Nat.mod_eq_of_lt q] at eq
  exact Prod.ext e.symm eq

theorem resolve_mark (v : ∀ i ∈ U, 1 < i) (g : Good U A) (l : Target U j B)
    (h : Below A B) (ma : a ∈ A) (mb : b ∈ A) (ne : b ≠ a) (eq : a.1 = b.1)
    (n : a ∉ B) : ∃ C ∈ repair A, Below C B := by
  obtain ⟨c,m,u⟩ := h a ma
  have neq : c.1 ≠ a.1 := fun e => n ((sub_eq u (g _ ma).2 (l.1 _ m).2 e).symm ▸ m)
  have size := v _ (l.1 _ m).1
  obtain ⟨d,r,dv,q,p⟩ := prime_bridge size (zero_lt_one.trans (v _ (g _ ma).1)) u.1 neq
  refine ⟨lowerOne A a d,repair_iff.mpr ⟨a,ma,b,mb,ne,Or.inr
    ⟨eq,lowers_iff.mpr ⟨d,r,⟨q,p⟩,rfl⟩⟩⟩,?_⟩
  intro o mo
  rcases mem_insert.mp mo with rfl|e
  · exact ⟨c,m,restrict_sub u dv⟩
  exact h _ (mem_of_mem_erase e)

theorem repair_lift (v : ∀ i ∈ U, 1 < i) (g : Good U A) (l : Target U j B)
    (h : Below A B) (need : ¬(A.card ≤ j ∧ Apart A)) :
    ∃ C ∈ repair A, Below C B := by
  by_cases cap : A.card ≤ j
  · have f : ¬Apart A := fun m => need ⟨cap,m⟩
    unfold Apart at f
    push Not at f
    obtain ⟨a,ma,b,mb,eq,ne⟩ := f
    by_cases m : a ∈ B
    · have n : b ∉ B := fun w => ne (l.2.2 _ m _ w eq)
      exact resolve_mark v g l h mb ma ne eq.symm n
    exact resolve_mark v g l h ma mb ne.symm eq m
  · unfold Below at h
    choose! f maps sub using h
    have bad : ¬Set.InjOn f A :=
      fun inj => cap ((card_le_card_of_injOn f (fun a m => maps a m) inj).trans l.2.1)
    unfold Set.InjOn at bad
    push Not at bad
    obtain ⟨a,ma,b,mb,z,ne⟩ := bad
    have fc := common_iff.mpr (show Sub a (f a) ∧ Sub b (f a) from
      ⟨sub _ ma,z.symm ▸ sub _ mb⟩)
    have pos := Nat.pos_of_dvd_of_pos (joint_left a b)
      (zero_lt_one.trans (v _ (g _ ma).1))
    have top := (v _ (l.1 _ (maps a ma)).1).trans_le (Nat.le_of_dvd pos fc.1)
    refine ⟨joinPair A a b,repair_iff.mpr ⟨a,ma,b,mb,ne.symm,Or.inl ⟨top,rfl⟩⟩,?_⟩
    intro w mw
    rcases mem_insert.mp mw with rfl|e
    · exact ⟨_,maps _ ma,fc⟩
    have m := mem_of_mem_erase (mem_of_mem_erase e)
    exact ⟨_,maps _ m,sub _ m⟩

end Erdos1189.Fusion
