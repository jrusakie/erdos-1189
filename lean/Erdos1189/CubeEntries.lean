import Erdos1189.CubePoints
/-! An integer reciprocal sum and two coordinate inequalities give every entry. -/
namespace Erdos1189.Phase
open Finset Erdos1189.Span
variable {K : Type} [Field K] {Z : Type} {ξ : K} {u v : List ℕ} {S T U : Finset ℕ}
    {L k m i j n r d z : ℕ} {b c : Index} {l : List Z} {x y w : Chain K Z}

variable {v₁ : ℚ} {P : Col}

theorem face_set (s : b.support ⊆ u.toFinset) :
    Face u b c ↔ c.support ⊆ u.toFinset ∧ ∀ j, b j ≤ c j ∧ c j ≤ b j + 1 := by
  constructor
  · intro h
    constructor
    · intro i t
      rcases h i with v|⟨m,_⟩
      · apply s
        rw [Finsupp.mem_support_iff,←v]
        exact Finsupp.mem_support_iff.mp t
      exact List.mem_toFinset.mpr m
    · intro i
      rcases h i with v|⟨_,v⟩ <;> omega
  · rintro ⟨t,h⟩ i
    have q := h i
    by_cases v : c i = b i
    · exact .inl v
    exact .inr ⟨List.mem_toFinset.mp (t (Finsupp.mem_support_iff.mpr (by omega))),by omega⟩

theorem member (f : u.Nodup) (h : Valid u.toFinset k b) :
    (c,v₁) ∈ balance L (vertices k b u) ↔
      v₁ = 1 ∧ L ∣ load L c ∧ Valid u.toFinset k c ∧
        ∀ j, b j ≤ c j ∧ c j ≤ b j + 1 := by
  rw [balance,List.mem_filter,vertex f h.2,face_set h.1,decide_eq_true_eq]
  unfold Valid
  tauto

theorem amount_one (h : P.Nodup) (a : ∀ t ∈ P, Prod.snd t = 1) (c : Index) :
    amount c P = if (c,1) ∈ P then 1 else 0 := by
  induction P with
  | nil => simp [amount]
  | cons p P ih =>
    obtain ⟨s,t⟩ := List.nodup_cons.mp h
    rcases p with ⟨b,v⟩
    have y : v = 1 := a _ List.mem_cons_self
    subst v
    rw [amount,ih t (fun w m => a w (List.mem_cons_of_mem _ m))]
    by_cases l : c = b
    · subst c; simp [s]
    simp [l]

theorem entry (f : u.Nodup) (h : Valid u.toFinset k b) (c : Index) :
    amount c (balance L (vertices k b u)) = 1 ↔
      L ∣ load L c ∧ Valid u.toFinset k c ∧ ∀ j, b j ≤ c j ∧ c j ≤ b j + 1 := by
  have a : ∀ t ∈ balance L (vertices k b u), Prod.snd t = 1 := by
    rintro ⟨d,v⟩ m
    exact ((member f h).mp m).1
  rw [amount_one (P:=balance L (vertices k b u)) (List.Nodup.filter _ (distinct f h.2)) a]
  split
  next v => exact iff_of_true rfl ((member f h).mp v).2
  next v => exact iff_of_false zero_ne_one (fun t => v ((member f h).mpr ⟨rfl,t⟩))

theorem zero_one (f : u.Nodup) (h : Valid u.toFinset k b) (c : Index) :
    amount c (balance L (vertices k b u)) = 0 ∨ amount c (balance L (vertices k b u)) = 1 := by
  have a : ∀ t ∈ balance L (vertices k b u), Prod.snd t = 1 := by
    rintro ⟨d,v⟩ m
    exact ((member f h).mp m).1
  rw [amount_one (P:=balance L (vertices k b u)) (List.Nodup.filter _ (distinct f h.2)) a]
  split <;> simp
end Erdos1189.Phase
