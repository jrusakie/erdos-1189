import Erdos1189.DcChain

namespace Erdos1189.Dense.Dc
open Finset
open scoped Classical
noncomputable section

def Adj (S : Scope) (E : ℕ → Ink) (U : Scope) (x : Word) : Prop :=
  ∀ j < S.card, bead S j ∈ U → bead S (j+1) ∈ U →
    EmptyAt {bead S j,bead S (j+1)} (E j) x

def barred (L : Ink) (p q : ℕ) (x : Word) : Scope := projected (atLetter L q (x q)) p

variable {S U A B C : Scope} {H : ℕ → Scope} {E : ℕ → Ink}
    {x y : Word} {p q j a : ℕ}

theorem distinct_open (h : 2 ≤ A.card) (lim : B.card + C.card ≤ 1) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a ∉ B ∧ b ∉ C := by
  by_cases hb : B.card = 0
  · obtain ⟨b,mb,nb⟩ := outside (U:=A) (V:=C) (by omega)
    obtain ⟨a,ma,na⟩ := outside (U:=A) (V:={b}) (by simp; omega)
    exact ⟨a,ma,b,mb,by simpa using na,by simp [card_eq_zero.mp hb],nb⟩
  have hc : C.card = 0 := by omega
  obtain ⟨a,ma,na⟩ := outside (U:=A) (V:=B) (by omega)
  obtain ⟨b,mb,nb⟩ := outside (U:=A) (V:={a}) (by simp; omega)
  exact ⟨a,ma,b,mb,Ne.symm (by simpa using nb),na,by simp [card_eq_zero.mp hc]⟩

theorem path_step (hj : j < S.card) (hp : bead S j = p)
    (start : ∀ k < S.card, bead S (k+1) = p → bead S k ∉ U)
    (old : Adj S E (U.erase p) x)
    (fresh : bead S (j+1) ∈ U → a ∉ barred (E j) p (bead S (j+1)) x) :
    Adj S E U (Function.update x p a) := by
  intro k hk mk mn z hz m
  have np : bead S (k+1) ≠ p := fun e => start k hk e mk
  obtain ⟨l,r⟩ := match_pair.mp m
  rw [Function.update_of_ne np] at r
  by_cases eq : bead S k = p
  · have ej := bead_inj hk hj (eq.trans hp.symm)
    subst k
    rw [hp,Function.update_self] at l
    exact fresh mn (projected_mem.mpr ⟨z,atLetter_mem.mpr ⟨hz,r.symm⟩,l.symm⟩)
  rw [Function.update_of_ne eq] at l
  exact old k hk (mem_erase.mpr ⟨eq,mk⟩) (mem_erase.mpr ⟨np,mn⟩)
    z hz (match_pair.mpr ⟨l,r⟩)

theorem path_pair (len : 2 ≤ S.card) (large : ∀ p ∈ S, 2 ≤ (H p).card)
    (edge : ∀ j < S.card, (E j).card ≤ 1) (hs : U ⊂ S) :
    ∃ x y : Word, (∀ p ∈ U, x p ∈ H p ∧ y p ∈ H p ∧ x p ≠ y p) ∧
                  Adj S E U x ∧ Adj S E U y := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases ne : U.Nonempty
    · obtain ⟨p,hp,start⟩ := chain_start hs ne
      obtain ⟨j,hj,ej⟩ := bead_onto (hs.1 hp)
      let q := bead S (j+1)
      have nq : q ≠ p := fun h => bead_diff len hj (ej.trans h.symm)
      obtain ⟨x,y,hxy,ax,ay⟩ := ih _ (erase_ssubset hp)
        (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) hs)
      have choosePair : ∃ a ∈ H p, ∃ b ∈ H p, a ≠ b ∧
          (q ∈ U → a ∉ barred (E j) p q x) ∧ (q ∈ U → b ∉ barred (E j) p q y) := by
        have size := large p (hs.1 hp)
        by_cases hq : q ∈ U
        · have e := (hxy q (mem_erase.mpr ⟨nq,hq⟩)).2.2
          have both := atLetter_exclusive (E j) q e
          have cap : (barred (E j) p q x).card + (barred (E j) p q y).card ≤ 1 :=
            (Nat.add_le_add (projected_card _ _) (projected_card _ _)).trans (both.trans (edge j hj))
          obtain ⟨a,ha,b,hb,en,l,r⟩ := distinct_open size cap
          exact ⟨a,ha,b,hb,en,fun _ => l,fun _ => r⟩
        obtain ⟨a,ha,b,hb,en⟩ := one_lt_card.mp size
        exact ⟨a,ha,b,hb,en,fun h => False.elim (hq h),fun h => False.elim (hq h)⟩
      obtain ⟨a,ha,b,hb,en,l,r⟩ := choosePair
      refine ⟨Function.update x p a,Function.update y p b,?_,
        path_step hj ej start ax l,path_step hj ej start ay r⟩
      intro s h
      by_cases e : s = p
      · simp [e,ha,hb,en]
      simpa [Function.update_of_ne e] using hxy s (mem_erase.mpr ⟨e,h⟩)
    rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨0,0,by simp,by simp [Adj],by simp [Adj]⟩

end
end Erdos1189.Dense.Dc
