import Erdos1189.Move

/-! A basis for all covers in a box of sizes and heights.
We only need the labels that have no strictly stronger generator.
Lowering the ceiling does not look at the residues again. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C S : Mask} {d x k : ℕ} {F : Collection}

def better (F : Collection) (A : Mask) := F.filter fun B => Leads B A

def basis (F : Collection) := F.filter fun A => ∀ B ∈ better F A, Leads A B

theorem mem_basis : A ∈ basis F ↔ A ∈ F ∧ ∀ B ∈ F, Leads B A → Leads A B := by
  simp [basis,better]

theorem generate (m : A ∈ F) : ∃ B ∈ basis F, Leads B A := by
  have ne : (better F A).Nonempty :=
    ⟨A,mem_filter.mpr ⟨m,sub_leads Subset.rfl⟩⟩
  obtain ⟨B,hb,mn⟩ := exists_min_image (better F A) (fun B => (better F B).card) ne
  obtain ⟨bf,ba⟩ := mem_filter.mp hb
  refine ⟨B,mem_basis.mpr ⟨bf,?_⟩,ba⟩
  intro C cf cb
  have sub : better F C ⊆ better F B := by
    intro D md
    obtain ⟨df,dc⟩ := mem_filter.mp md
    exact mem_filter.mpr ⟨df,dc.trans cb⟩
  have eq := eq_of_subset_of_card_le sub (mn C (mem_filter.mpr ⟨cf,cb.trans ba⟩))
  have mem : B ∈ better F C := eq.symm ▸ (show B ∈ better F B from
    mem_filter.mpr ⟨bf,sub_leads Subset.rfl⟩)
  exact (mem_filter.mp mem).2

def Winner (k x : ℕ) (A : Mask) :=
  IsCoveringSet A ∧ A.card ≤ k ∧ ∀ d ∈ A, d ≤ x

def Represents (k x : ℕ) (F : Collection) :=
  (∀ A ∈ F, Winner k x A) ∧ (∀ A, Winner k x A → ∃ B ∈ F, Leads B A)

theorem Represents.trim (r : Represents k x F) : Represents k x (basis F) := by
  refine ⟨fun _ h => r.1 _ (mem_basis.mp h).1,fun A w => ?_⟩
  obtain ⟨B,hb,ba⟩ := r.2 A w
  obtain ⟨C,hc,cb⟩ := generate hb
  exact ⟨C,hc,cb.trans ba⟩

theorem Represents.critical (r : Represents k x F) (m : A ∈ basis F) :
    IsIrreducibleCoveringSet A := by
  obtain ⟨af,best⟩ := mem_basis.mp m
  obtain ⟨ha,e,b⟩ := r.1 A af
  refine ⟨ha,fun T st ct => ?_⟩
  obtain ⟨B,hb,bt⟩ := r.2 T ⟨ct,(card_le_card st.1).trans e,fun _ h => b _ (st.1 h)⟩
  exact (card_lt_card st).not_ge ((best B hb (bt.trans (sub_leads st.1))).card.trans bt.card)

theorem same_degree (h : Leads B A) (ir : IsIrreducibleCoveringSet A)
    (win : IsCoveringSet B) : B.card = A.card := by
  obtain ⟨T,ts,c,ht⟩ := h.transfer win ir.1.1
  have eq := Subset.antisymm ts (Classical.byContradiction fun hn => ir.2 T ⟨ts,hn⟩ ht)
  exact c.symm.trans (congrArg card eq)

def descend (x : ℕ) (F : Collection) := F.biUnion (moves x)

theorem Represents.down (r : Represents k (x+1) F) : Represents k x (descend (x+1) F) := by
  constructor
  · intro B hb
    obtain ⟨A,m,g⟩ := mem_biUnion.mp hb
    obtain ⟨h,c,e⟩ := r.1 _ m
    rcases mem_moves.mp g with ⟨n,rfl⟩ | ⟨t,d,l,u,dv,nd,rfl⟩
    · exact ⟨h,c,fun z hz => Nat.le_of_lt_succ (lt_of_le_of_ne (e _ hz) (by rintro rfl; contradiction))⟩
    · have info : ∀ b ∈ shift A (x+1) d, 1 < b ∧ b ≤ x := by
        intro z hz
        rcases mem_insert.mp hz with rfl|hs
        · exact ⟨l,by omega⟩
        obtain ⟨ne,t⟩ := mem_erase.mp hs
        exact ⟨h.1 _ t,Nat.le_of_lt_succ (lt_of_le_of_ne (e _ t) ne)⟩
      obtain ⟨T,sub,eq,win⟩ :=
        (shift_match nd dv).transfer h (fun b hb => (info b hb).1)
      have same := shift_card t nd
      rw [eq_of_subset_of_card_le sub (same.trans eq.symm).le] at win
      exact ⟨win,same.le.trans c,fun z hz => (info z hz).2⟩
  · rintro B ⟨h,c,e⟩
    obtain ⟨A,m,g⟩ := r.2 B ⟨h,c,fun b hb => (e b hb).trans (Nat.le_succ _)⟩
    by_cases t : x+1 ∈ A
    · have n : x+1 ∉ B := fun p => Nat.not_succ_le_self _ (e _ p)
      obtain ⟨d,hd,nd,dv,gm⟩ := g.lower_one t n
      exact ⟨_,mem_biUnion.mpr ⟨A,m,mem_moves.mpr (Or.inr
        ⟨t,d,h.1 d hd,Nat.lt_succ_iff.mpr (e d hd),dv,nd,rfl⟩)⟩,gm⟩
    · exact ⟨A,mem_biUnion.mpr ⟨A,m,mem_moves.mpr (Or.inl ⟨t,rfl⟩)⟩,g⟩

end Erdos1189.Transport
