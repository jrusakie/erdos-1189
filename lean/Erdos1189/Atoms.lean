import Erdos1189.Edges

/-! A class algebra. Each input class must be subsumed by an output
class. The subsumption map is deliberately not required to be injective. -/
namespace Erdos1189.Fusion
open Finset Grid Transport
abbrev Atom := ℕ × ℕ
abbrev Demand := Finset Atom
abbrev Family := Finset Demand
variable {a b c : Atom} {A B C : Demand} {U : Mask} {d e r s t z j : ℕ}

def Sub (a b : Atom) := b.1 ∣ a.1 ∧ a.2 ≡ b.2 [MOD b.1]
def Below (A B : Demand) := ∀ a ∈ A, ∃ b ∈ B, Sub a b
def Good (U : Mask) (A : Demand) := ∀ a ∈ A, a.1 ∈ U ∧ a.2 < a.1
def Apart (A : Demand) := ∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b
def Target (U : Mask) (j : ℕ) (A : Demand) := Good U A ∧ A.card ≤ j ∧ Apart A
def Span (n : ℕ) (A : Demand) := ∀ z < n, ∃ a ∈ A, z ≡ a.2 [MOD a.1]

instance (a b) : Decidable (Sub a b) := by unfold Sub; infer_instance
instance (A B) : Decidable (Below A B) := by unfold Below; infer_instance
instance (A) : Decidable (Apart A) := by unfold Apart; infer_instance

theorem Sub.refl (a : Atom) : Sub a a := ⟨dvd_refl _,Nat.ModEq.refl _⟩
theorem Sub.trans (h : Sub a b) (g : Sub b c) : Sub a c :=
  ⟨g.1.trans h.1,(h.2.of_dvd g.1).trans g.2⟩
theorem Below.refl (A : Demand) : Below A A := fun a m => ⟨_,m,Sub.refl a⟩
theorem Below.trans (h : Below A B) (g : Below B C) : Below A C := by
  intro a m
  obtain ⟨b,v,l⟩ := h a m
  obtain ⟨c,w,u⟩ := g b v
  exact ⟨c,w,l.trans u⟩
theorem Below.both (h : Below A C) (g : Below B C) : Below (A ∪ B) C := by
  intro a m
  exact (mem_union.mp m).elim (h a) (g a)
theorem Below.span (h : Below A B) (g : Span t A) : Span t B := by
  intro z l
  obtain ⟨a,m,q⟩ := g z l
  obtain ⟨b,n,v⟩ := h a m
  exact ⟨b,n,(q.of_dvd v.1).trans v.2⟩

def gap (r s : ℕ) := r-s + (s-r)
theorem gap_iff : d ∣ gap r s ↔ r ≡ s [MOD d] := by
  rcases le_total r s with h|h
  · rw [gap,Nat.sub_eq_zero_of_le h,zero_add,Nat.modEq_iff_dvd' h]
  · rw [gap,Nat.sub_eq_zero_of_le h,add_zero,←Nat.modEq_iff_dvd' h]
    exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

def joint (a b : Atom) := Nat.gcd (Nat.gcd a.1 b.1) (gap a.2 b.2)
def restrictTo (a : Atom) (d : ℕ) : Atom := (d,a.2 % d)
def fuse (a b : Atom) := restrictTo a (joint a b)

theorem sub_restrict (a : Atom) (dv : d ∣ a.1) : Sub a (restrictTo a d) :=
  ⟨dv,(Nat.mod_modEq _ _).symm⟩
theorem restrict_sub (v : Sub a c) (dv : c.1 ∣ d) : Sub (restrictTo a d) c :=
  ⟨dv,((Nat.mod_modEq a.2 d).of_dvd dv).trans v.2⟩

theorem joint_left (a b : Atom) : joint a b ∣ a.1 :=
  (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
theorem joint_right (a b : Atom) : joint a b ∣ b.1 :=
  (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
theorem sub_fuse_left (a b : Atom) : Sub a (fuse a b) := sub_restrict a (joint_left a b)
theorem sub_fuse_right (a b : Atom) : Sub b (fuse a b) := by
  have v : a.2 ≡ b.2 [MOD joint a b] := gap_iff.mp (Nat.gcd_dvd_right _ _)
  exact ⟨joint_right a b,v.symm.trans (Nat.mod_modEq _ _).symm⟩
theorem common_iff : Sub (fuse a b) c ↔ Sub a c ∧ Sub b c := by
  refine ⟨fun h => ⟨(sub_fuse_left _ _).trans h,(sub_fuse_right _ _).trans h⟩,?_⟩
  rintro ⟨u,v⟩
  exact restrict_sub u (Nat.dvd_gcd (Nat.dvd_gcd u.1 v.1) (gap_iff.mpr (u.2.trans v.2.symm)))

end Erdos1189.Fusion
