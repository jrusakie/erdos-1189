import Erdos1189.HgFork

/-! Preselect first-absent pivots using prime-power incidences on the
parent. For each label, only its own highest power of each prime is
needed. The filter neither deletes a row nor stabilizes a child. -/
namespace Erdos1189.Sieved
open Finset Grid

namespace Ja

def users (D : Mask) (p a : ℕ) := D.filter (fun i => p^a ∣ i)

def ties (D : Mask) (d : ℕ) :=
  d.primeFactors.filter (fun p => (users D p (d.factorization p)).card = p)

def required (G R : Mask) (d : ℕ) := R ∪ G.filter (· < d)

end Ja

open Ja

def pivots (k : ℕ) (G R D : Mask) : Mask :=
  if k < D.card then
    (G \ R).filter fun d =>
      let Q := required G R d
      Q.card ≤ k ∧ ∀ p ∈ ties D d,
        p ≤ D.card-k ∧ Disjoint Q (users D p (d.factorization p))
  else ∅

variable {k p a b d i : ℕ} {G R D A : Mask}

namespace Ja

theorem mem_pivots :
    d ∈ pivots k G R D ↔ k < D.card ∧ d ∈ G \ R ∧
      (required G R d).card ≤ k ∧
      ∀ p ∈ ties D d, p ≤ D.card-k ∧
        Disjoint (required G R d) (users D p (d.factorization p)) := by
  by_cases e : k < D.card <;> simp only [pivots,e,↓reduceIte,mem_filter,
    notMem_empty,true_and,false_and]

theorem nested (D : Mask) (p : ℕ) (u : a ≤ b) : users D p b ⊆ users D p a := by
  intro i hi
  obtain ⟨m,v⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨m,(Nat.pow_dvd_pow p u).trans v⟩

theorem enough (s : Stable D) (m : i ∈ D) (t : p ∈ i.primeFactors) :
    p ≤ (users D p (i.factorization p)).card := by
  have q : i ∈ Profile.peel D := (le_of_eq (show D = Profile.peel D from s)) m
  exact (mem_filter.mp q).2 p t

theorem sufficient (s : Stable D) (h : ∀ i ∈ D, 1 < i) (m : i ∈ D)
    (pr : p.Prime) (pos : 0 < a) (dv : p^a ∣ i) :
    p ≤ (users D p a).card := by
  have ne := ne_of_gt (Nat.zero_lt_one.trans (h i m))
  have pf := Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p pos.ne').trans dv,ne⟩
  exact (enough s m pf).trans (card_le_card (nested D p
    ((pr.pow_dvd_iff_le_factorization ne).mp dv)))

/-- Removing a user forces the whole tight group out of any stable child. -/
theorem excluded (h : ∀ i ∈ D, 1 < i) (m : d ∈ D) (t : p ∈ ties D d)
    (s : A ⊆ D.erase d) (st : Stable A) :
    Disjoint A (users D p (d.factorization p)) := by
  obtain ⟨f,c⟩ := mem_filter.mp t
  obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp f
  have sub := s.trans (erase_subset _ _)
  have lt : users A p (d.factorization p) ⊂ users D p (d.factorization p) := by
    refine ⟨filter_subset_filter _ sub,fun z => ?_⟩
    have e : d ∈ users D p (d.factorization p) := mem_filter.mpr ⟨m,Nat.ordProj_dvd d p⟩
    exact notMem_erase _ _ (s (mem_filter.mp (z e)).1)
  apply disjoint_left.mpr
  intro i hi u
  have low := sufficient st (fun j hj => h j (sub hj)) hi pr
    (pr.factorization_pos_of_dvd ne dv) (mem_filter.mp u).2
  exact (card_lt_card lt).not_ge (c.le.trans low)

/-- Any admitted proposal passes the preselection, including the slack test. -/
theorem keep (s : G ⊆ D) (h : ∀ i ∈ D, 1 < i)
    (e : k < D.card) (m : d ∈ G \ R) (ok : admitted k (branch G R D d)) :
    d ∈ pivots k G R D := by
  let A := kernel (D.erase d)
  have sub : A ⊆ D.erase d := shrink _
  have g : required G R d ⊆ A := ok.1
  have tall : k ≤ A.card := ok.2.2
  refine mem_pivots.mpr ⟨e,m,ok.2.1,fun p t => ?_⟩
  have dis := excluded h (s (mem_sdiff.mp m).1) t sub (closed _)
  have count := card_le_card (union_subset (filter_subset (fun i => p^(d.factorization p) ∣ i) D)
    (sub.trans (erase_subset d D)))
  change (users D p (d.factorization p) ∪ A).card ≤ D.card at count
  rw [card_union_of_disjoint dis.symm,(mem_filter.mp t).2] at count
  refine ⟨?_,dis.mono_left g⟩
  apply Nat.le_of_add_le_add_right (b:=k)
  rw [Nat.sub_add_cancel e.le]
  exact (Nat.add_le_add_left tall p).trans count

end Ja

theorem pivots_eq (s : G ⊆ D) (h : ∀ i ∈ D, 1 < i) :
    ((pivots k G R D).image (branch G R D)).filter (admitted k) = forks k G R D := by
  ext B
  constructor
  · intro a
    obtain ⟨y,ok⟩ := mem_filter.mp a
    obtain ⟨d,m,rfl⟩ := mem_image.mp y
    have u := mem_pivots.mp m
    exact mem_forks.mpr ⟨u.1,ok,d,u.2.1,rfl⟩
  intro a
  obtain ⟨e,ok,d,m,rfl⟩ := mem_forks.mp a
  exact mem_filter.mpr ⟨mem_image.mpr ⟨d,keep s h e m ok,rfl⟩,ok⟩

namespace Ja

/-- Outside every tight group, deleting one label preserves stability. -/
theorem ordinary (u : Stable D) (h : ∀ i ∈ D, 1 < i) (m : d ∈ D)
    (f : ¬ (ties D d).Nonempty) : Stable (D.erase d) := by
  apply Subset.antisymm _ (Profile.fewer _)
  intro i hi
  refine mem_filter.mpr ⟨hi,fun p hp => ?_⟩
  let a := i.factorization p
  have t : p ≤ (users D p a).card := enough u (mem_erase.mp hi).2 hp
  by_cases hit : p^a ∣ d
  · obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp hp
    have pos : 0 < a := pr.factorization_pos_of_dvd ne dv
    have dn := ne_of_gt (Nat.zero_lt_one.trans (h d m))
    have pf : p ∈ d.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p pos.ne').trans hit,dn⟩
    have lt : p < (users D p a).card := by
      by_contra! e
      have sub := nested D p ((pr.pow_dvd_iff_le_factorization dn).mp hit)
      exact f ⟨p,mem_filter.mpr ⟨pf,le_antisymm ((card_le_card sub).trans e) (enough u m pf)⟩⟩
    have sub : (users D p a).erase d ⊆ users (D.erase d) p a := by
      intro j hj
      obtain ⟨nd,z⟩ := mem_erase.mp hj
      obtain ⟨w,r⟩ := mem_filter.mp z
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨nd,w⟩,r⟩
    refine le_trans ?_ (card_le_card sub)
    rw [card_erase_of_mem (show d ∈ users D p a from mem_filter.mpr ⟨m,hit⟩)]
    omega
  refine t.trans (card_le_card ?_)
  intro j hj
  obtain ⟨w,r⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => hit (e ▸ r),w⟩,r⟩

theorem ordinary_ok (s : G ⊆ D) (v : Good k R D) (h : ∀ i ∈ D, 1 < i)
    (x : d ∈ pivots k G R D) (f : ¬ (ties D d).Nonempty) :
    admitted k (branch G R D d) := by
  obtain ⟨e,m,c,_⟩ := mem_pivots.mp x
  obtain ⟨dg,dr⟩ := mem_sdiff.mp m
  have st := ordinary v.2.1 h (s dg) f
  have fixed : D.erase d ⊆ kernel (D.erase d) :=
    (Profile.interval st (Subset.refl _) _).1
  have small : required G R d ⊆ D.erase d := by
    refine subset_erase.mpr ⟨union_subset v.1.1 ((filter_subset _ _).trans s),fun z => ?_⟩
    exact (lt_irrefl d) (mem_filter.mp ((mem_union.mp z).resolve_left dr)).2
  refine ⟨small.trans fixed,c,le_trans ?_ (card_le_card fixed)⟩
  rw [card_erase_of_mem (s dg)]
  omega

theorem ordinary_count (s : G ⊆ D) (v : Good k R D) (h : ∀ i ∈ D, 1 < i) :
    ((pivots k G R D).filter (fun d => ¬ (ties D d).Nonempty)).card ≤
    (forks k G R D).card := by
  let L := (pivots k G R D).filter (fun d => ¬ (ties D d).Nonempty)
  have child (i) (m : i ∈ L) : (branch G R D i).2 = D.erase i := by
    obtain ⟨a,b⟩ := mem_filter.mp m
    have row := s (mem_sdiff.mp (mem_pivots.mp a).2.1).1
    have st := ordinary v.2.1 h row b
    exact Subset.antisymm (shrink _) (Profile.interval st (Subset.refl _) _).1
  apply card_le_card_of_injOn (branch G R D)
  · intro d m
    obtain ⟨a,b⟩ := mem_filter.mp m
    have z := mem_pivots.mp a
    exact mem_forks.mpr ⟨z.1,ordinary_ok s v h a b,d,z.2.1,rfl⟩
  intro i x j y eq
  have a : D.erase i = D.erase j :=
    (child _ x).symm.trans ((congrArg Prod.snd eq).trans (child _ y))
  by_contra ne
  have row := s (mem_sdiff.mp (mem_pivots.mp (mem_filter.mp x).1).2.1).1
  exact notMem_erase i D (a.symm ▸ (mem_erase.mpr ⟨ne,row⟩ : i ∈ D.erase j))

/-- All tight powers of the same prime have identical user sets. -/
theorem same_group (t : p ∈ ties D d) (u : p ∈ ties D i) :
    users D p (d.factorization p) = users D p (i.factorization p) := by
  have a := (mem_filter.mp t).2
  have b := (mem_filter.mp u).2
  rcases le_total (i.factorization p) (d.factorization p) with le|le
  · exact eq_of_subset_of_card_le (nested D p le) (b.trans a.symm).le
  exact (eq_of_subset_of_card_le (nested D p le) (a.trans b.symm).le).symm

theorem first (s : G ⊆ D) (x : d ∈ pivots k G R D) (y : i ∈ pivots k G R D)
    (t : p ∈ ties D d) (u : p ∈ ties D i) : d ≤ i := by
  by_contra! lt
  have di := (mem_pivots.mp x).2.2.2 p t
  have m := (mem_sdiff.mp (mem_pivots.mp y).2.1).1
  have earlier : i ∈ required G R d := mem_union_right _ (mem_filter.mpr ⟨m,lt⟩)
  apply disjoint_left.mp di.2 earlier
  rw [same_group t u]
  exact mem_filter.mpr ⟨s m,Nat.ordProj_dvd i p⟩

theorem tied_count (s : G ⊆ D) :
    ((pivots k G R D).filter (fun d => (ties D d).Nonempty)).card ≤ D.card-k := by
  let owner (d : ℕ) := if t : (ties D d).Nonempty then (ties D d).min' t else 0
  have owns (d) (m : (ties D d).Nonempty) : owner d ∈ ties D d := by
    rw [show owner d = (ties D d).min' m from dite_eq_left m]
    exact min'_mem _ _
  have q : (Ioc 0 (D.card-k)).card = D.card-k := by rw [Nat.card_Ioc,Nat.sub_zero]
  rw [← q]
  apply card_le_card_of_injOn owner
  · intro d m
    obtain ⟨a,b⟩ := mem_filter.mp m
    have pf := owns _ b
    have pr := (Nat.mem_primeFactors.mp (mem_filter.mp pf).1).1
    exact mem_Ioc.mpr ⟨pr.pos,((mem_pivots.mp a).2.2.2 _ pf).1⟩
  intro i x j y eq
  obtain ⟨a,b⟩ := mem_filter.mp x
  obtain ⟨c,e⟩ := mem_filter.mp y
  have u := owns i b
  have w : owner i ∈ ties D j := eq.symm ▸ owns j e
  exact le_antisymm (first s a c u w) (first s c a w u)

end Ja

theorem pivots_bound (s : G ⊆ D) (v : Good k R D) (h : ∀ i ∈ D, 1 < i) :
    (pivots k G R D).card ≤ (forks k G R D).card + (D.card-k) := by
  rw [← card_filter_add_card_filter_not (s:=pivots k G R D) (fun d => (ties D d).Nonempty),
      add_comm]
  exact Nat.add_le_add (ordinary_count s v h) (tied_count s)

end Erdos1189.Sieved
