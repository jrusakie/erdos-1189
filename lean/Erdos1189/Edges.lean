import Erdos1189.Fronts

namespace Erdos1189.Transport
open Finset Grid
variable {A B U : Mask} {d b k x : ℕ} {P N : Collection}

def ClosedBelow (U : Mask) : Prop :=
  ∀ a ∈ U, ∀ b : ℕ, 1 < b → b ∣ a → b ∈ U

theorem pool_closed (x : ℕ) : ClosedBelow (pool x) := by
  intro a ha b hb dv
  obtain ⟨r,h⟩ := mem_filter.mp ha
  obtain ⟨lo,hi⟩ := mem_Icc.mp r
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,(Nat.le_of_dvd (by omega) dv).trans hi⟩,?_⟩
  intro p hp
  obtain ⟨pr,e,_⟩ := Nat.mem_primeFactors.mp hp
  exact h _ (Nat.mem_primeFactors.mpr ⟨pr,e.trans dv,by omega⟩)

theorem fall (pos : ∀ a ∈ A, 1 < a) (m : b ∈ A) (n : d ∉ A)
    (h : d ∣ b) :
    ∃ u ∈ A, ∃ p v : ℕ, Nat.Prime p ∧ v*p = u ∧ d ∣ v ∧ v ∉ A ∧
      Leads (shift A u v) (shift A b d) := by
  let V := A.filter fun v => d ∣ v ∧ v ∣ b
  obtain ⟨u,mem,low⟩ := exists_min_image V id
    ⟨b,mem_filter.mpr ⟨m,h,dvd_refl b⟩⟩
  obtain ⟨ua,du,ub⟩ := mem_filter.mp mem
  obtain ⟨t,eq⟩ := du
  have ne : t ≠ 1 := by
    intro e
    rw [e,mul_one] at eq
    exact n (eq ▸ ua)
  obtain ⟨p,hp,q,g⟩ := Nat.exists_prime_and_dvd ne
  let v := d*q
  have ev : v*p = u := by rw [eq,g,mul_comm p,mul_assoc]
  have lt : v < u := by
    have le : 0 < v := Nat.pos_of_dvd_of_pos
      (show v ∣ u from ⟨p,ev.symm⟩) (zero_lt_one.trans (pos _ ua))
    have l := Nat.mul_lt_mul_of_pos_left hp.one_lt le
    rwa [mul_one,ev] at l
  have vd : d ∣ v := dvd_mul_right _ _
  have nv : v ∉ A := by
    intro i
    exact lt.not_ge (low _ (mem_filter.mpr ⟨i,vd,(show v ∣ u from ⟨p,ev.symm⟩).trans ub⟩))
  exact ⟨u,ua,p,v,hp,ev,vd,nv,rewire ua nv n ub vd⟩

/-- It suffices to inspect the free prime steps. -/
theorem rim_criterion (good : ∀ a ∈ U, 1 < a) (down : ClosedBelow U) :
    Rim k U P A ↔ OpenAt k U P A ∧
      ∀ u ∈ A, ∀ p v : ℕ, Nat.Prime p → v*p = u → 1 < v → v ∉ A →
        blockedBy P (shift A u v) := by
  constructor
  · rintro ⟨o,h⟩
    refine ⟨o,fun u m p v _ e l n => ?_⟩
    have dv : v ∣ u := ⟨p,e.symm⟩
    by_contra ng
    have op : OpenAt k U P (shift A u v) :=
      ⟨insert_subset (down u (o.1 m) v l dv) ((erase_subset _ _).trans o.1),
        (shift_card m n).trans o.2.1,ng⟩
    exact n ((h _ op (shift_match n dv)) ▸ (show v ∈ shift A u v from mem_insert_self _ _))
  · rintro ⟨o,r⟩
    refine ⟨o,fun B e g => ?_⟩
    apply Eq.symm
    apply eq_of_subset_of_card_le _ (e.2.1.trans o.2.1.symm).le
    intro b m
    by_contra nb
    obtain ⟨d,h,n,z,z'⟩ := g.lower_one m nb
    obtain ⟨u,ua,p,v,hp,ev,vd,nv,s⟩ := fall (fun a ha => good _ (o.1 ha)) m n z
    have vl := (good d (e.1 h)).trans_le
      (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (show v ∣ u from ⟨p,ev.symm⟩)
        (zero_lt_one.trans (good _ (o.1 ua)))) vd)
    exact e.2.2 ((r u ua p v hp ev vl nv).trans (s.trans z'))

theorem candidates_closed (x N : ℕ) : ClosedBelow (candidates x N) := by
  intro a ma b hb dv
  obtain ⟨m,g⟩ := mem_filter.mp ma
  exact mem_filter.mpr ⟨pool_closed x a m b hb dv,dv.trans g⟩

end Erdos1189.Transport
