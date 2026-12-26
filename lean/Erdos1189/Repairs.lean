import Erdos1189.Atoms

/-! Local repairs. Too many requirements force a common parent.
Conflicting marks on the same modulus force a prime descent. -/
namespace Erdos1189.Fusion
open Finset Grid Transport
variable {a b c : Atom} {A B C : Demand} {U : Mask} {d e r s t z j : ℕ}

def joinPair (A : Demand) (a b : Atom) := insert (fuse a b) ((A.erase a).erase b)
def lowerOne (A : Demand) (a : Atom) (d : ℕ) := insert (restrictTo a d) (A.erase a)
def lowers (A : Demand) (a : Atom) :=
  ((Ico 2 a.1).filter (fun d => d ∣ a.1 ∧ (a.1 / d).Prime)).image (lowerOne A a)

def repair (A : Demand) : Family :=
  A.biUnion fun a => (A.erase a).biUnion fun b =>
    (if 1 < joint a b then {joinPair A a b} else ∅) ∪
    (if a.1 = b.1 then lowers A a else ∅)

theorem choice_iff {p : Prop} [Decidable p] {F : Family} :
    C ∈ (if p then F else ∅) ↔ p ∧ C ∈ F := by split <;> simp_all

theorem repair_iff : C ∈ repair A ↔ ∃ a ∈ A, ∃ b ∈ A, b ≠ a ∧
    ((1 < joint a b ∧ C = joinPair A a b) ∨ (a.1 = b.1 ∧ C ∈ lowers A a)) := by
  simp only [repair,mem_biUnion,mem_erase,mem_union,choice_iff,mem_singleton]
  grind

theorem lowers_iff : C ∈ lowers A a ↔
    ∃ d ∈ Ico 2 a.1, (d ∣ a.1 ∧ (a.1/d).Prime) ∧ lowerOne A a d = C := by
  simp only [lowers,mem_image,mem_filter,and_assoc]

theorem mass_insert (A : Demand) (a : Atom) :
    (∑ r ∈ insert a A, r.1) ≤ a.1 + (∑ r ∈ A,r.1) := by
  by_cases m : a ∈ A
  · rw [insert_eq_of_mem m]
    omega
  · rw [sum_insert m]

def mass (A : Demand) := ∑ a ∈ A, a.1

theorem repair_step (v : ∀ i ∈ U, 1 < i) (cl : ClosedBelow U)
    (g : Good U A) (m : C ∈ repair A) :
    Good U C ∧ Below A C ∧ mass C < mass A := by
  obtain ⟨a,ma,b,mb,n,u⟩ := repair_iff.mp m
  have x := (g a ma).1
  have p := v _ x
  have q := v _ (g b mb).1
  have ea := add_sum_erase A Prod.fst ma
  rcases u with ⟨l,rfl⟩|⟨_,i⟩
  · have eb := add_sum_erase (A.erase a) Prod.fst (mem_erase.mpr ⟨n,mb⟩)
    have h := joint_left a b
    refine ⟨?_,?_,?_⟩
    · intro t mt
      rcases mem_insert.mp mt with rfl|e
      · exact ⟨cl _ x _ l h,Nat.mod_lt _ (by omega)⟩
      exact g t (mem_of_mem_erase (mem_of_mem_erase e))
    · intro t mt
      by_cases ta : t = a
      · subst t
        exact ⟨_,mem_insert_self _ _,sub_fuse_left _ _⟩
      by_cases tb : t = b
      · subst t
        exact ⟨_,mem_insert_self _ _,sub_fuse_right _ _⟩
      exact ⟨t,mem_insert_of_mem (mem_erase.mpr ⟨tb,mem_erase.mpr ⟨ta,mt⟩⟩),Sub.refl t⟩
    · apply (mass_insert _ _).trans_lt
      have u : (fuse a b).1 ≤ a.1 := Nat.le_of_dvd (by omega) h
      unfold mass
      omega
  · obtain ⟨d,w,⟨dv,_⟩,rfl⟩ := lowers_iff.mp i
    obtain ⟨l,lt⟩ := mem_Ico.mp w
    refine ⟨?_,?_,?_⟩
    · intro t mt
      rcases mem_insert.mp mt with rfl|e
      · exact ⟨cl _ x _ l dv,Nat.mod_lt _ (by omega)⟩
      exact g t (mem_of_mem_erase e)
    · intro t mt
      by_cases ta : t = a
      · subst t
        exact ⟨_,mem_insert_self _ _,sub_restrict _ dv⟩
      exact ⟨t,mem_insert_of_mem (mem_erase.mpr ⟨ta,mt⟩),Sub.refl t⟩
    · apply (mass_insert _ _).trans_lt
      have h : (restrictTo a d).1 < a.1 := lt
      unfold mass
      omega

end Erdos1189.Fusion
