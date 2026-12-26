import Erdos1189.Headings
import Erdos1189.HeavySet
/-! Project an integer onto a timeline of prime digits. The product
of the read primes, counted with their multiplicities, suffices. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Incidence
open Real
variable {N k n m i j r s B C h p : ℕ} {a b d : ℝ} {A H : Finset ℕ}
    {L : List (Place N)} {P Q Y : ℕ → Finset ℕ}

local instance (priority := high) (N : ℕ) : DecidableEq (Place N) := Classical.typeDecidableEq _

def base {N : ℕ} (j : Place N) := j.fst.val

theorem level_count (v : m ≤ n) :
    (univ.filter fun i : Fin n => i.val < m).card = m := by
  refine Eq.trans ?_ (card_range m)
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · exact fun _ t => mem_range.mpr (mem_filter.mp t).2
  · exact fun _ _ _ _ e => Fin.ext e
  · intro j t
    have u := mem_range.mp t
    exact ⟨⟨j,u.trans_le v⟩,mem_filter.mpr ⟨mem_univ _,u⟩,rfl⟩

theorem support_product (z : N ≠ 0) (v : m ∣ N) :
    ∏ j ∈ support N m, base j = m := by
  have t := ne_zero_of_dvd_ne_zero z v
  rw [support,prod_filter,Fintype.prod_sigma]
  have e (p : N.primeFactors) :
      ∏ j : Fin (N.factorization p.val),
        (if j.val < m.factorization p.val then base (N:=N) ⟨p,j⟩ else 1)
      = p.val ^ m.factorization p.val := by
    change ∏ j : Fin (N.factorization p.val),
      (if j.val < m.factorization p.val then p.val else 1) = _
    rw [←prod_filter,prod_const,level_count ((Nat.factorization_le_iff_dvd t z).mpr v p.val)]
  refine (prod_congr rfl fun p _ => e p).trans ?_
  rw [prod_coe_sort N.primeFactors (fun p => p ^ m.factorization p)]
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization t).symm
  symm
  refine prod_subset (Nat.primeFactors_mono v z) ?_
  intro p _ u
  rw [Erdos1189BBMST.factorization_eq_zero_of_notMem_primeFactors u,pow_zero]

def columns (L : List (Place N)) (i : ℕ) :=
  if v : i < L.length then base L[i] else 0

theorem columns_at (v : i < L.length) : columns L i = base L[i] := by simp [columns,v]
theorem columns_padded (L : List (Place N)) : Padded (columns L) L.length :=
  fun _ v => by simp [columns,v.not_gt]

def before (L : List (Place N)) (i m : ℕ) :=
  (range i).filter fun j => ∃ v : j < L.length, L[j] ∈ support N m

theorem before_sub (L : List (Place N)) (i m : ℕ) : before L i m ⊆ range i :=
  filter_subset _ _

theorem before_mem (u : i ≤ L.length) :
    j ∈ before L i m ↔ ∃ v : j < i, L[j]'(v.trans_le u) ∈ support N m := by
  rw [before,mem_filter,mem_range]
  exact ⟨fun ⟨v,_,e⟩ => ⟨v,e⟩,fun ⟨v,e⟩ => ⟨v,v.trans_le u,e⟩⟩

theorem before_product (g : L.Nodup) (u : i ≤ L.length) (m : ℕ) :
    ∏ j ∈ before L i m, columns L j = ∏ j ∈ seen L i ∩ support N m, base j := by
  refine prod_bij (fun j t => L[j]'((mem_range.mp (before_sub _ _ _ t)).trans_le u)) ?_ ?_ ?_ ?_
  · intro j t
    obtain ⟨v,l⟩ := (before_mem u).mp t
    exact mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_take_iff_getElem.mpr
      ⟨j,lt_min v (v.trans_le u),rfl⟩),l⟩
  · intro i _ j _ e
    exact g.getElem_inj_iff.mp e
  · intro j t
    obtain ⟨v,q⟩ := mem_inter.mp t
    obtain ⟨i,p,rfl⟩ := List.mem_take_iff_getElem.mp (List.mem_toFinset.mp v)
    exact ⟨i,(before_mem u).mpr ⟨(lt_min_iff.mp p).1,q⟩,rfl⟩
  · exact fun _ t => columns_at ((mem_range.mp (before_sub _ _ _ t)).trans_le u)


def after (L : List (Place N)) (i : ℕ) :=
  live (support N) (univ \ seen L i)

theorem after_mem {x : Place N} :
    x ∈ after L i m ↔ x ∉ seen L i ∧ x ∈ support N m := by
  simp only [after,live,mem_inter,mem_sdiff,mem_univ,true_and]

theorem read_row (z : N ≠ 0) (v : m ∣ N) (g : L.Nodup) (u : i ≤ L.length) :
    (∏ j ∈ before L i m, columns L j) * (∏ j ∈ after L i m, base j) = m := by
  rw [before_product g u]
  have e : after L i m = support N m \ seen L i := by
    ext x
    rw [after_mem,mem_sdiff,and_comm]
  have w : support N m \ seen L i = support N m \ (seen L i ∩ support N m) := by
    ext x
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [e,w,mul_comm,prod_sdiff inter_subset_right,support_product z v]

end
end Erdos1189.Refined
