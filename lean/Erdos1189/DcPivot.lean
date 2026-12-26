import Erdos1189.DcPath

/-! If the ends of the directed edges do not allow two separate words
immediately, fix one common letter and cut there. -/
namespace Erdos1189.Dense.Dc
open Finset
open scoped Classical
noncomputable section

def badEnd (S : Scope) (E : ℕ → Ink) (f : ℕ → ℕ) (p : ℕ) :=
  ((range S.card).filter fun j => f j = p).biUnion fun j => projected (E j) p

def outEnd (S : Scope) (E : ℕ → Ink) := badEnd S E (bead S)
def inEnd (S : Scope) (E : ℕ → Ink) := badEnd S E (fun j => bead S (j+1))

def Thin (S : Scope) (x y : Word) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, x p = y p → x q = y q → p = q

variable {S U : Scope} {H : ℕ → Scope} {E : ℕ → Ink} {f : ℕ → ℕ}
    {x y : Word} {p q a j : ℕ}

theorem badEnd_mem : a ∈ badEnd S E f p ↔
    ∃ j < S.card, f j = p ∧ a ∈ projected (E j) p := by
  simp [badEnd,and_assoc]

theorem badEnd_card (edge : ∀ j < S.card, (E j).card ≤ 1)
    (inj : ∀ {i j}, i < S.card → j < S.card → f i = f j → i = j) (p : ℕ) :
    (badEnd S E f p).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro a ha b hb
  obtain ⟨i,hi,ei,ma⟩ := badEnd_mem.mp ha
  obtain ⟨j,hj,ej,mb⟩ := badEnd_mem.mp hb
  obtain rfl := inj hi hj (ei.trans ej.symm)
  exact card_le_one.mp ((projected_card _ _).trans (edge i hi)) a ma b mb

theorem badEnd_absent (h : a ∉ badEnd S E f p) (hj : j < S.card)
    (he : f j = p) (z : Word) (hz : z ∈ E j) : a ≠ z p := by
  intro e
  exact h (badEnd_mem.mpr ⟨j,hj,he,projected_mem.mpr ⟨z,hz,e.symm⟩⟩)

theorem pin_safe (left : a ∉ outEnd S E p) (right : a ∉ inEnd S E p)
    (old : Adj S E (S.erase p) x) : Adj S E S (Function.update x p a) := by
  intro j hj l r z hz h
  obtain ⟨el,er⟩ := match_pair.mp h
  by_cases lp : bead S j = p
  · rw [lp,Function.update_self] at el
    exact badEnd_absent left hj lp z hz el
  by_cases rp : bead S (j+1) = p
  · rw [rp,Function.update_self] at er
    exact badEnd_absent right hj rp z hz er
  rw [Function.update_of_ne lp] at el
  rw [Function.update_of_ne rp] at er
  exact old j hj (mem_erase.mpr ⟨lp,l⟩) (mem_erase.mpr ⟨rp,r⟩)
    z hz (match_pair.mpr ⟨el,er⟩)

theorem adjacent_pair (len : 2 ≤ S.card) (large : ∀ p ∈ S, 2 ≤ (H p).card)
    (edge : ∀ j < S.card, (E j).card ≤ 1) :
    ∃ x y : Word, (∀ p ∈ S, x p ∈ H p ∧ y p ∈ H p) ∧
                  Adj S E S x ∧ Adj S E S y ∧ Thin S x y := by
  by_cases h : ∀ p ∈ S, ∃ a b : ℕ, a ∈ H p ∧ b ∈ H p ∧
      a ∉ outEnd S E p ∧ b ∉ inEnd S E p ∧ a ≠ b
  · choose! x y e using h
    refine ⟨x,y,fun p hp => ⟨(e p hp).1,(e p hp).2.1⟩,?_,?_,?_⟩
    · intro j hj l _ z hz r
      exact badEnd_absent (e _ l).2.2.1 hj rfl z hz (match_pair.mp r).1
    · intro j hj _ r z hz h
      exact badEnd_absent (e _ r).2.2.2.1 hj rfl z hz (match_pair.mp h).2
    exact fun p hp _ _ eq _ => False.elim ((e p hp).2.2.2.2 eq)
  obtain ⟨p,hp⟩ := not_forall.mp h
  obtain ⟨hp,hn⟩ := not_forall.mp hp
  have capO : (outEnd S E p).card ≤ 1 := badEnd_card edge bead_inj p
  have capI : (inEnd S E p).card ≤ 1 := badEnd_card edge bead_succ_inj p
  have size := large _ hp
  obtain ⟨a,ma,na⟩ := outside (U:=H p) (V:=outEnd S E p) (by omega)
  obtain ⟨b,mb,nb⟩ := outside (U:=H p) (V:=inEnd S E p) (by omega)
  have e : a = b := by
    by_contra ne
    exact hn ⟨a,b,ma,mb,na,nb,ne⟩
  subst b
  obtain ⟨x,y,hxy,ax,ay⟩ := path_pair len large edge (erase_ssubset hp)
  refine ⟨Function.update x p a,Function.update y p a,?_,pin_safe na nb ax,pin_safe na nb ay,?_⟩
  · intro q hq
    by_cases qp : q = p
    · simp [qp,ma]
    obtain ⟨l,r,_⟩ := hxy q (mem_erase.mpr ⟨qp,hq⟩)
    simp [Function.update_of_ne qp,l,r]
  have only (q : ℕ) (hq : q ∈ S) (eq : Function.update x p a q = Function.update y p a q) :
      q = p := by
    by_contra nq
    rw [Function.update_of_ne nq,Function.update_of_ne nq] at eq
    exact (hxy q (mem_erase.mpr ⟨nq,hq⟩)).2.2 eq
  exact fun q hq r hr eq er => (only q hq eq).trans (only r hr er).symm

theorem Thin.no_match (h : Thin S x y) (hu : U ⊆ S) (hc : 2 ≤ U.card) :
    ¬Match U x y := by
  intro m
  have : U.card ≤ 1 := card_le_one.mpr fun p hp q hq =>
    h _ (hu hp) _ (hu hq) (m _ hp) (m _ hq)
  omega

end
end Erdos1189.Dense.Dc
