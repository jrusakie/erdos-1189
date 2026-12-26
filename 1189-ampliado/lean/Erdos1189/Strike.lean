import Erdos1189.BestOffer
/-! One blocking injection yields a disjunction without listing other images.
The query at a node needs only one solution with the best (height, degree). -/
namespace Erdos1189.Transport.Direct
open Finset Grid
variable {A B C D G M R U T : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

def conflicts (P : Collection) (A : Mask) := P.filter fun C => yes C A = true

theorem conflicts_free : ¬(conflicts P A).Nonempty ↔ ¬blockedBy P A := by
  simp [conflicts,blockedBy,Finset.Nonempty,yes_iff]

def strike (P : Collection) (A : Mask) (h : (conflicts P A).Nonempty) :=
  witness (readOne (conflicts P A) h) A

theorem strike_ok (h : (conflicts P A).Nonempty) :
    strike P A h ⊆ A ∧ blockedBy P (strike P A h) := by
  obtain ⟨m,l⟩ := mem_filter.mp (readOne_info h).1
  obtain ⟨q,_,u⟩ := witness_ok l
  exact ⟨q,_,m,u⟩

theorem strike_branch (h : (conflicts P A).Nonempty) (o : ¬blockedBy P B) (s : B ⊆ D) :
    ∃ d ∈ strike P A h, B ⊆ D.erase d := by
  have n : ¬ strike P A h ⊆ B := fun z => o ((strike_ok h).2.trans (sub_leads z))
  obtain ⟨d,l,t⟩ := not_subset.mp n
  exact ⟨d,l,fun i m => mem_erase.mpr ⟨fun e => t (e ▸ m),s m⟩⟩

def optimum (k : ℕ) (D : Mask) := best (options k D)

theorem optimum_info (v : ∀ i ∈ D, 1 < i) (h : (optimum k D).Nonempty) :
    let A := readOne (optimum k D) h
    Demand k D A ∧ ∀ B, Demand k D B → Better A B := by
  obtain ⟨t,c⟩ := best_OK (show readOne (optimum k D) h ∈ best (options k D) from
    (readOne_info h).1)
  refine ⟨options_sound v t,fun B m => ?_⟩
  obtain ⟨Y,y,b⟩ := options_complete v m
  exact (c Y y).trans b

theorem optimum_live (v : ∀ i ∈ D, 1 < i) (m : Demand k D A) : (optimum k D).Nonempty := by
  obtain ⟨B,g,_⟩ := options_complete v m
  obtain ⟨A,u,_⟩ := best_exists g
  exact ⟨A,u⟩

def OpenDemand (k : ℕ) (P : Collection) (D A : Mask) := Demand k D A ∧ ¬blockedBy P A

def cut (k : ℕ) (P : Collection) : ℕ → Mask → Collection
  | 0,_ => ∅
  | n+1,D =>
    if h : (optimum k D).Nonempty then
      let A := readOne (optimum k D) h
      if e : (conflicts P A).Nonempty then
        best ((strike P A e).biUnion fun d => cut k P n (D.erase d))
      else {A}
    else ∅

theorem cut_small (k : ℕ) (P : Collection) (n : ℕ) (D : Mask) :
    (cut k P n D).card ≤ 1 := by
  cases n with
  | zero => simp [cut]
  | succ n =>
    rw [cut]
    dsimp only
    split
    · split
      · exact best_small _
      · simp
    · simp

end Erdos1189.Transport.Direct
