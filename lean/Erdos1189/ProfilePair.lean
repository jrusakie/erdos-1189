import Erdos1189.ProfileVoucher
namespace Erdos1189.Profile
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open Transport Transport.Direct
variable {y : ℕ} {w : Index → FieldAt k} {F : Collection}
variable {f : ℕ → Mask} {Q : Mask → Prop} [DecidablePred Q] {B : Raw R} {M : List Index}
    {G : Mask} {y₀ : Index}

/-! Two independent vouchers. At a shallow depth only soundness is
required. At full depth every optimum has a pair of finite vouchers. -/

variable {V W : Raw (FieldAt k)}

def pair (k x r : ℕ) (A : Mask) (P : Collection) (V W : Raw (FieldAt k)) :=
  A ⊆ core k x ∧ A.card = k ∧ height A = x ∧ IsCoveringSet A ∧ Positive k P ∧
  clears k r (properSize k) (fun _ => ∅) A V = true ∧
  clears k r (free P) (recipient P) (core k (x-1)) W = true

theorem verify (t : pair k x r A P V W) :
    IsIrreducibleCoveringSet A ∧ A.card = k ∧ height A = x ∧ IsLeast (largestModulus k) x := by
  obtain ⟨s,c,l,b,p,h,g⟩ := t
  have v := rejects (monochrome k) (size_down k) (s.trans (contained k x)) h
  have u := rejects (recipients P) (free_down P) (contained k (x-1)) g
  have i : IsIrreducibleCoveringSet A := by
    refine ⟨b,fun S e a => ?_⟩
    have q := (card_lt_card e).trans_eq c
    exact v ⟨S,e.1,q.le,q,a⟩
  subst x
  refine ⟨i,c,rfl,⟨A,i,c,at_height b.nonempty⟩,?_⟩
  rintro n ⟨S,j,d,m⟩
  by_contra! a
  exact u ⟨S,kept j d.le (fun _ z => Nat.le_sub_one_of_lt (lt_of_le_of_lt (m.2 z) a)),
    d.le,conflicts_free.mpr (p.open_of j d Subset.rfl).2.2,j.1⟩

theorem necessary (i : IsIrreducibleCoveringSet A) (c : A.card = k) (l : height A = x)
    (g : IsLeast (largestModulus k) x) (a : Global.adequate k x r) :
    ∃ P V W, pair k x r A P V W := by
  subst x
  have s := kept i c.le (at_height i.1.nonempty).2
  obtain ⟨V,v⟩ := produces (monochrome k) (size_down k) (s.trans (contained k _)) a (by
    rintro ⟨T,t,_,p,b⟩
    exact i.2 _ ⟨t,fun z => not_le.mpr (show T.card < k from p) ((card_le_card z).trans' c.ge)⟩ b)
  obtain ⟨F,z⟩ := finite_rep k (height A-1)
  have p := short_ok z Subset.rfl
  have y := contained k (height A-1)
  obtain ⟨W,w⟩ := produces (recipients _) (free_down _) y (Global.smaller a (Nat.sub_le _ _))
      (Q:=free (short k F)) (by
    rintro ⟨T,t,b,h,m⟩
    have u : T ⊆ pool (height A-1) := by
      intro j e
      have j' := mem_Icc.mp (mem_filter.mp (y (t e))).1
      exact mem_filter.mpr ⟨mem_Icc.mpr j',by
        intro d a
        obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp a
        exact (pow_le_pow_right₀ pr.one_le
          (Nat.succ_le_succ (pr.factorization_pos_of_dvd ne dv))).trans
            ((mem_filter.mp (y (t e))).2 d a).2⟩
    have q := (short_iff (filter_subset _ _) z u).not.mp (conflicts_free.mp h)
    have e : T.card = k := b.eq_of_not_lt (fun v => q ⟨T,Subset.rfl,v,m⟩)
    have j : IsIrreducibleCoveringSet T :=
      ⟨m,fun B f l => q ⟨B,f.1,(card_lt_card f).trans_eq e,l⟩⟩
    have e' := g.2 (show height T ∈ largestModulus k from ⟨T,j,e,at_height m.nonempty⟩)
    have b' := height_le (within (k:=k) (A:=T) (x:=height A-1) ⟨u,b,m⟩).2.2
    have j' := i.1.1 _ (at_height i.1.nonempty).1
    omega)
  exact ⟨_,V,W,s,c,rfl,i.1,p,v,w⟩


theorem exact_pair : IsLeast (largestModulus k) x ↔
    ∃ A P V W, pair k x (k+1) A P V W := by
  constructor
  · intro l
    obtain ⟨A,i,c,b⟩ := l.1
    exact ⟨A,necessary i c ((at_height i.1.nonempty).unique b) l (Global.enough k x)⟩
  rintro ⟨_,_,_,_,t⟩
  exact (verify t).2.2.2

end Erdos1189.Profile
