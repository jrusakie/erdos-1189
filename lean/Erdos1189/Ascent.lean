import Erdos1189.Canonical

/-!
A generating support is a local maximum. A strict improvement under
divisor matching always admits a single deletion or a single prime step.
-/
namespace Erdos1189.Transport
open Finset Grid
variable {A B : Mask} {d b k x : ℕ} {F : Collection}

theorem Leads.cover (h : Leads B A) (win : IsCoveringSet B)
    (pos : ∀ a ∈ A, 1 < a) : IsCoveringSet A := by
  obtain ⟨_,sub,_,c⟩ := h.transfer win pos
  exact extend_cover c pos sub

theorem Leads.tighten (h : Leads B A) (m : b ∈ B) (n : b ∉ A) :
    ∃ d ∈ A, d ∣ b ∧ Leads B (shift A d b) := by
  obtain ⟨f,inj,ok⟩ := h.route
  have hh : Leads (B.erase b) (A.erase (f b)) := by
    refine Route.leads (f:=f) ⟨inj.mono (show (↑(B.erase b) : Set ℕ) ⊆ B
      from erase_subset _ _),fun i hi => ?_⟩
    obtain ⟨ne,t⟩ := mem_erase.mp hi
    exact ⟨mem_erase.mpr ⟨fun e => ne (inj t m e),(ok i t).1⟩,(ok i t).2⟩
  exact ⟨f b,(ok b m).1,(ok b m).2,hh.add (dvd_refl b) (fun hb => n (mem_of_mem_erase hb))⟩

theorem rewire {u v : ℕ} (m : d ∈ A) (n : b ∉ A) (nu : v ∉ A)
    (du : d ∣ u) (pb : v ∣ b) :
    Leads (shift A d b) (shift A u v) := by
  have hh : Leads (A.erase d) (A.erase u) := by
    by_cases e : d = u
    · subst u
      exact sub_leads Subset.rfl
    have eq1 : (A.erase d).erase u = (A.erase u).erase d := erase_right_comm
    have add := (sub_leads (Subset.refl ((A.erase u).erase d)) :
        Leads ((A.erase u).erase d) ((A.erase u).erase d))
    rw [←eq1] at add
    have v := add.add du (notMem_mono (erase_subset _ _) (notMem_erase _ _))
    rw [eq1,insert_erase (mem_erase.mpr ⟨e,m⟩)] at v
    exact v
  have eb : (shift A d b).erase b = A.erase d :=
    erase_insert (fun e => n (mem_of_mem_erase e))
  rw [← eb] at hh
  exact hh.add pb (fun e => nu (mem_of_mem_erase e))
theorem stair (pos : ∀ a ∈ A, 1 < a) (m : d ∈ A) (n : b ∉ A)
    (h : d ∣ b) :
    ∃ u ∈ A, ∃ p : ℕ, Nat.Prime p ∧ u*p ∣ b ∧ u*p ∉ A ∧
      Leads (shift A d b) (shift A u (u*p)) := by
  let V := A.filter fun v => d ∣ v ∧ v ∣ b
  obtain ⟨u,mem,high⟩ := exists_max_image V id
    ⟨d,mem_filter.mpr ⟨m,dvd_refl d,h⟩⟩
  obtain ⟨ua,du,ub⟩ := mem_filter.mp mem
  obtain ⟨t,eq⟩ := ub
  have ne : t ≠ 1 := by
    intro e
    rw [e,mul_one] at eq
    exact n (eq.symm ▸ ua)
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd ne
  have pb : u*p ∣ b := eq.symm ▸ mul_dvd_mul_left u dv
  have nu : u*p ∉ A := by
    intro v
    have le : u*p ≤ u := high _ (mem_filter.mpr ⟨v,du.trans (dvd_mul_right _ _),pb⟩)
    have lt := Nat.mul_lt_mul_of_pos_left hp.one_lt (zero_lt_one.trans (pos u ua))
    rw [mul_one] at lt
    exact lt.not_ge le
  refine ⟨u,ua,p,hp,pb,nu,?_⟩
  exact rewire m n nu du pb

def Peak (x : ℕ) (A : Mask) :=
  ∀ d ∈ A, ∀ p : ℕ, Nat.Prime p → d*p ≤ x → d*p ∉ A →
    ¬IsCoveringSet (shift A d (d*p))

theorem Represents.prime_test (r : Represents k x F) :
    A ∈ basis F ↔ Winner k x A ∧ IsIrreducibleCoveringSet A ∧ Peak x A := by
  rw [r.mem_iff]
  constructor
  · rintro ⟨w,z⟩
    refine ⟨w,r.critical (r.mem_iff.mpr ⟨w,z⟩),?_⟩
    intro d m p _ b nd c
    have win : Winner k x (shift A d (d*p)) := by
      refine ⟨c,(shift_card m nd).le.trans w.2.1,fun v mv => ?_⟩
      rcases mem_insert.mp mv with rfl|e
      · exact b
      · exact w.2.2 _ (mem_of_mem_erase e)
    have route : Leads (shift A d (d*p)) A := by
      have g := shift_match (x:=d*p) (A:=shift A d (d*p)) (d:=d)
        (by simp [shift,show d ≠ d*p by rintro h; exact nd (h ▸ m)]) (dvd_mul_right _ _)
      rwa [show shift (shift A d (d*p)) (d*p) d = A by
        rw [shift,shift,erase_insert (fun e => nd (mem_of_mem_erase e)),insert_erase m]] at g
    exact nd (z _ win route ▸ (show d*p ∈ shift A d (d*p) from mem_insert_self _ _))
  · rintro ⟨w,ir,pk⟩
    refine ⟨w,fun B wb h => ?_⟩
    apply eq_of_subset_of_card_le _ (same_degree h ir wb.1).ge
    intro b mb
    by_contra n
    obtain ⟨d,m,dv,t⟩ := h.tighten mb n
    obtain ⟨u,ua,p,hp,pb,nu,g⟩ := stair ir.1.1 m n dv
    have l := Nat.le_of_dvd (zero_lt_one.trans (wb.1.1 _ mb)) pb
    refine pk u ua p hp (l.trans (wb.2.2 _ mb)) nu ((t.trans g).cover wb.1 ?_)
    intro a ma
    rcases mem_insert.mp ma with rfl|e
    · exact one_lt_mul_of_lt_of_le (ir.1.1 _ ua) hp.one_lt.le
    · exact ir.1.1 a (mem_of_mem_erase e)

end Erdos1189.Transport
