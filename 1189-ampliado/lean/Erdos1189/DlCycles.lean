import Erdos1189.DlSieve

/-! Each cycle contains two disjoint batches. Almost every positive
integer has a prime divisor in each batch of every cycle. -/
namespace Erdos1189.Dense.Dl
open Finset Filter
open scoped Classical
noncomputable section

variable {K : ℕ} {S : Scope} {ε : ℝ}

theorem batch_sparse (hs : Clear K S) (he : 0 < ε)
    (ht : ((volume S).totient : ℝ) ≤ ε/2 * (volume S : ℝ)) :
    Sparse (fun t => ¬(volume S).Coprime t) ε := by
  let a := volume S
  have ha : 0 < a := Finset.prod_pos fun p hp => (hs p hp).1.pos
  filter_upwards [eventually_ge_atTop a] with H hH
  have sub : misses (fun t => ¬a.Coprime t) H ⊆ (Ico 1 (1+H)).filter a.Coprime := by
    intro t h
    obtain ⟨⟨ht,le⟩,free⟩ := mem_misses.mp h
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨ht,by omega⟩,not_not.mp free⟩
  have le : a * (H / a + 1) ≤ 2*H := by
    rw [mul_add,mul_one]
    have := Nat.mul_div_le H a
    omega
  have hc := (card_le_card sub).trans (Nat.Ico_filter_coprime_le 1 H ha.ne')
  calc
    _ ≤ (a.totient : ℝ) * (↑(H / a + 1 : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ ε/2 * a * (↑(H / a + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = ε/2 * (↑(a*(H / a + 1) : ℕ) : ℝ) := by rw [Nat.cast_mul,mul_assoc]
    _ ≤ ε/2 * (2*(H : ℝ)) := mul_le_mul_of_nonneg_left (by exact_mod_cast le) (by positivity)
    _ = _ := by ring

theorem batch_divisor (hs : Clear K S) (t : ℕ) (ht : 0 < t)
    (h : ¬(volume S).Coprime t) : ∃ p ∈ S, p ∈ t.primeFactors := by
  rw [volume,Nat.coprime_prod_left_iff] at h
  push Not at h
  obtain ⟨p,hp,np⟩ := h
  have pr := (hs p hp).1
  exact ⟨p,hp,Nat.mem_primeFactors.mpr ⟨pr,Classical.byContradiction fun h => np (pr.coprime_iff_not_dvd.mpr h),ht.ne'⟩⟩

theorem double_batch (K : ℕ) (he : 0 < ε) : ∃ S, Clear K S ∧ 3 ≤ S.card ∧
    Sparse (fun t : ℕ => 2 ≤ (t.primeFactors ∩ S).card) ε := by
  have e : 0 < ε/2 := by positivity
  obtain ⟨A,ha,ca,ta⟩ := tiny_phi K (half_pos e)
  obtain ⟨B,hb,_,tb⟩ := tiny_phi (max K (A.sup id)) (half_pos e)
  refine ⟨A ∪ B,?_,ca.trans (card_le_card subset_union_left),
    Sparse.join (batch_sparse ha e ta) (batch_sparse hb e tb) ?_⟩
  · intro p hp
    rcases mem_union.mp hp with x|x
    · exact ha p x
    exact ⟨(hb p x).1,(le_max_left ..).trans_lt (hb p x).2⟩
  intro t ht na nb
  obtain ⟨p,hp,dp⟩ := batch_divisor ha t ht na
  obtain ⟨q,hq,dq⟩ := batch_divisor hb t ht nb
  have le : p ≤ A.sup id := le_sup (f:=id) hp
  have ne := ((le.trans (le_max_right ..)).trans_lt (hb q hq).2).ne
  have sub : ({p,q} : Scope) ⊆ t.primeFactors ∩ (A ∪ B) := by
    apply insert_subset_iff.mpr
    exact ⟨mem_inter.mpr ⟨dp,mem_union_left _ hp⟩,
      singleton_subset_iff.mpr (mem_inter.mpr ⟨dq,mem_union_right _ hq⟩)⟩
  simpa [ne] using card_le_card sub

theorem cycles (K l : ℕ) (he : 0 < ε) : ∃ f : ℕ → Scope, Markers l f ∧
    Clear K (markers l f) ∧ Sparse (fun t : ℕ => Reads l f t.primeFactors) ε := by
  induction l generalizing ε with
  | zero =>
    refine ⟨fun _ => ∅,by simp [Markers],by simp [Clear,markers],?_⟩
    filter_upwards with H
    simpa [misses,Reads] using (show (0:ℝ) ≤ ε * H by positivity)
  | succ l ih =>
    obtain ⟨f,hm,hf,miss⟩ := ih (half_pos he)
    let L := markers l f
    obtain ⟨S,hs,sz,sieve⟩ := double_batch (max K (L.sup id)) (half_pos he)
    let g (i : ℕ) := if i = l then S else f i
    have old {i : ℕ} (hi : i < l) : g i = f i := ite_eq_right hi.ne
    have new : g l = S := ite_eq_left rfl
    have incl {i : ℕ} (hi : i < l) : f i ⊆ L := fun p hp =>
      mem_biUnion.mpr ⟨i,mem_range.mpr hi,hp⟩
    have sep {i : ℕ} (hi : i < l) : Disjoint (f i) S := by
      refine disjoint_left.mpr fun p hp hq => ?_
      have le : p ≤ L.sup id := le_sup (f:=id) (incl hi hp)
      exact (hs p hq).2.not_ge (le.trans (le_max_right ..))
    refine ⟨g,⟨?_,?_⟩,?_,Sparse.join miss sieve ?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
      · rw [old h]; exact hm.1 i h
      rw [new]; exact sz
    · intro i hi j hj ne
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with a|rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with b|rfl
      · rw [old a,old b]; exact hm.2 _ a _ b ne
      · rw [old a,new]; exact sep a
      · rw [new,old b]; exact (sep b).symm
      exact (ne rfl).elim
    · intro p hp
      obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
      rcases Nat.lt_succ_iff_lt_or_eq.mp (mem_range.mp hi) with a|rfl
      · rw [old a] at hp; exact hf p (incl a hp)
      rw [new] at hp
      exact ⟨(hs p hp).1,(le_max_left ..).trans_lt (hs p hp).2⟩
    intro t _ h₁ h₂ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with a|rfl
    · rw [old a]; exact h₁ _ a
    rw [new]; exact h₂

end
end Erdos1189.Dense.Dl
