import Erdos1189.Pastings
namespace Erdos1189.Compression
open Finset Matrix Erdos1189.Register Erdos1189.Span Erdos1189.Tape Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {α β γ : Type} {S₀ : Type} [Fintype S₀]
variable {e c b z : Index} {P : Collection} {w : Quote k} {A S T C : Mask}

/-! Locate a cut charging at most floor(k/2) nonzero letters on
either side. The pivot itself is free, even for an odd budget. -/

def mass (S : Mask) : List ℕ → ℕ
  | [] => 0
  | i::u => (if i ∈ S then 1 else 0) + mass S u

theorem measure (S : Mask) (d : u.Nodup) : mass S u = (u.toFinset ∩ S).card := by
  induction u with
  | nil => simp [mass]
  | cons i u ih =>
    obtain ⟨v,q⟩ := List.nodup_cons.mp d
    rw [mass,ih q,List.toFinset_cons]
    by_cases h : i ∈ S
    · rw [insert_inter_of_mem h,card_insert_of_notMem (by simp [v]),ite_eq_left h,Nat.add_comm]
    rw [insert_inter_of_notMem h,ite_eq_right h,zero_add]

theorem cut {a b : ℕ} (l : u ≠ []) (z : mass S u ≤ a+b+1) :
    ∃ left i right, u = left++i::right ∧ mass S left ≤ a ∧ mass S right ≤ b := by
  induction u generalizing a with
  | nil => contradiction
  | cons j u ih =>
    rw [mass] at z
    by_cases t : mass S u ≤ b
    · exact ⟨[],j,u,rfl,Nat.zero_le _,t⟩
    have d : u ≠ [] := by rintro rfl; simp [mass] at t
    let m := if j ∈ S then 1 else 0
    change m + _ ≤ _ at z
    obtain ⟨v,i,w,e,h,g⟩ := ih (a:=a-m) d (by omega)
    rw [e]
    have y : m ≤ a := by omega
    exact ⟨j::v,i,w,rfl,show m + mass S v ≤ a by omega,g⟩

def ribbon (S : Mask) (r i : ℕ) := if i ∈ S then Icc 1 (r+1) else {0}

theorem count_bound (S : Mask) (r : ℕ) (u : List ℕ) :
    (opts (ribbon S r) u).card ≤ (r+1)^mass S u := by
  induction u with
  | nil => simp [mass,opts]
  | cons i u ih =>
    rw [opts,mass,pow_add]
    refine card_image_le.trans ?_
    rw [card_product]
    refine Nat.mul_le_mul ?_ ih
    by_cases h : i ∈ S <;> simp [ribbon,h]

theorem pin (d : u.Nodup) (s : S ⊆ u.toFinset) (m : e ∈ opts (power r) u) :
    e ∈ opts (ribbon S r) u ↔ e.support = S := by
  obtain ⟨v,b⟩ := (power_iff d).mp m
  rw [opts_iff d,and_iff_right v]
  constructor
  · intro l
    ext i
    by_cases z : i ∈ u
    · have h := l i z
      by_cases a : i ∈ S <;> simp [ribbon,a] at h <;> simp [a,Finsupp.mem_support_iff] <;> omega
    exact iff_of_false (fun j => z (List.mem_toFinset.mp (v j)))
      (fun j => z (List.mem_toFinset.mp (s j)))
  rintro rfl i z
  have t := b i z
  by_cases a : e i = 0 <;> simp [ribbon,Finsupp.mem_support_iff,a]
  omega

end
end Erdos1189.Compression
