import Erdos1189.TwelveRoom
/-! Contract disjoint nonempty packets into elements of a common small group. -/
namespace Erdos1189.Pattern
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {u v : List ℕ} {S T U D : Finset ℕ}
    {L k m i j n r d : ℕ} {b c : Index} {a g : ℕ → ℕ} {f p : Index → ℚ}

variable {w : ℕ → ℕ} {A B C : Finset ℕ} {x y z : ℕ}

def Gives (w : ℕ → ℕ) (A : Finset ℕ) (x : ℕ) :=
  ∃ T ⊆ A, T.Nonempty ∧ ∑ i ∈ T, w i = x

theorem single (w : ℕ → ℕ) (d : ℕ) : Gives w {d} (w d) :=
  ⟨{d},Subset.rfl,singleton_nonempty _,sum_singleton _ _⟩

theorem Gives.mono (h : Gives w A x) (t : A ⊆ B) : Gives w B x := by
  obtain ⟨T,s,v,e⟩ := h
  exact ⟨T,s.trans t,v,e⟩

theorem Gives.join (h : Gives w A x) (t : Gives w B y) (d : Disjoint A B) :
    Gives w (A ∪ B) (x+y) := by
  obtain ⟨S,u,f,rfl⟩ := h
  obtain ⟨T,v,_,rfl⟩ := t
  exact ⟨_,union_subset_union u v,f.mono subset_union_left,sum_union (Disjoint.mono u v d)⟩

theorem sums (h : Gives w A x) (t : Gives w B y) (l : Gives w C z)
    (d : Disjoint A B) (e : Disjoint A C) (f : Disjoint B C) (m : i ∈ tails x y z) :
    Gives w (A ∪ B ∪ C) i := by
  simp only [tails,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.mono (subset_union_left.trans subset_union_left)
  · exact t.mono (subset_union_right.trans subset_union_left)
  · exact l.mono subset_union_right
  · exact (h.join t d).mono subset_union_left
  · exact (h.join l e).mono (union_subset_union subset_union_left Subset.rfl)
  · exact (t.join l f).mono (union_subset_union subset_union_right Subset.rfl)
  exact (h.join t d).join l (disjoint_union_left.mpr ⟨e,f⟩)

def numerator (a : ℕ → ℕ) (i : ℕ) := a i * (72/i)

theorem binary_packet (a : ℕ → ℕ) :
    ∃ x, Gives (numerator a) {8,24} (6*x) := by
  let w := numerator a
  have g : 6 ∣ w 8 ∨ 6 ∣ w 24 ∨ 6 ∣ w 8 + w 24 := by
    norm_num [w,numerator]
    omega
  rcases g with ⟨x,v⟩|⟨x,v⟩|⟨x,v⟩
  · exact ⟨x,by rw [←v]; exact (single w 8).mono (by decide)⟩
  · exact ⟨x,by rw [←v]; exact (single w 24).mono (by decide)⟩
  exact ⟨x,by rw [←v]; exact ((single w 8).join (single w 24) (by decide)).mono (by decide)⟩

theorem ternary_packet (a : ℕ → ℕ) :
    ∃ y, Gives (numerator a) {9,18,36} (6*y) := by
  let w := numerator a
  have g : ∃ t ∈ tails (w 9) (w 18) (w 36), 6 ∣ t := by
    have v (t : ℕ) (e : 2 ∣ t) : t%6 = 0 ∨ t%6 = 2 ∨ t%6 = 4 := by omega
    have H := v (a 9 * 8) ((by decide : 2 ∣ 8).trans (dvd_mul_left ..))
    have J := v (a 18 * 4) ((by decide : 2 ∣ 4).trans (dvd_mul_left ..))
    have K := v (a 36 * 2) (dvd_mul_left ..)
    norm_num [w,numerator,tails]
    omega
  obtain ⟨t,m,y,rfl⟩ := g
  exact ⟨y,(sums (single w 9) (single w 18) (single w 36)
    (by decide) (by decide) (by decide) m).mono (by decide)⟩
end
end Erdos1189.Pattern
