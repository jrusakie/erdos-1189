import Erdos1189.Locks

/-! Local arithmetic criterion for the exact minimum. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C S : Mask} {d x n k q : ℕ} {F : Collection}

theorem win_after (r : Represents k x F) (m : A ∈ tips k F) (e : x ∈ A)
    (l : 1 < d) (u : d < x) (dv : d ∣ x) (nd : d ∉ A) :
    Winner k (x-1) (shift A x d) := by
  cases x with
  | zero => omega
  | succ x =>
    exact r.roll.1 _ (mem_biUnion.mpr ⟨A,(mem_filter.mp m).1,
      mem_moves.mpr (Or.inr ⟨e,d,l,u,dv,nd,rfl⟩)⟩)

theorem replacement (r : Represents k x F) (m : A ∈ tips k F) (e : x ∈ A)
    (l : 1 < d) (u : d < x) (dv : d ∣ x) (nd : d ∉ A) :
    IsIrreducibleCoveringSet (shift A x d) ↔ ¬prevents (basis F) k (A.erase x) d := by
  obtain ⟨c,cap,bnd⟩ := win_after r m e l u dv nd
  have eq := (shift_card e nd).trans (mem_filter.mp m).2
  rw [prevents_iff m nd]
  constructor
  · rintro h ⟨C,mC,lt,g⟩
    exact lt.ne ((same_degree g h (r.trim.1 C mC).1).trans eq)
  · refine fun n => ⟨c,fun T st ct => ?_⟩
    obtain ⟨C,mC,ht⟩ := r.trim.2 T ⟨ct,(card_le_card st.1).trans cap,
        fun d hd => (bnd _ (st.1 hd)).trans (Nat.sub_le x 1)⟩
    exact n ⟨C,mC,ht.card.trans_lt ((card_lt_card st).trans_le eq.le),ht.trans (sub_leads st.1)⟩

/-- No residue choices, lists of possible smaller families or deletion
oracles are required after obtaining the basis. -/
theorem endpoint (r : Represents k x F) :
    IsLeast (largestModulus k) x ↔ (tips k F).Nonempty ∧ Locked k x F := by
  constructor
  · intro l
    have cert := (boundary r).mpr l
    refine ⟨cert.2.1,fun A m => ?_⟩
    obtain ⟨_,c,hg⟩ := cert.witness m
    refine ⟨hg.1,fun d e dv nd => ?_⟩
    obtain ⟨hd,u⟩ := mem_Ico.mp e
    by_contra n
    have ir := (replacement r m hg.1 hd u dv nd).mpr n
    have g := isGreatest_max' _ ir.1.nonempty
    have b := (win_after r m hg.1 hd u dv nd).2.2 _ g.1
    have ge := l.2 ⟨_,ir,(shift_card hg.1 nd).trans c,g⟩
    omega
  · rintro ⟨m,lock⟩
    have minBound (z : ℕ) (hz : z ∈ largestModulus k) : x ≤ z := by
      by_contra! less
      obtain ⟨S,ir,cs,g⟩ := hz
      obtain ⟨A,b,c,h,_⟩ := r.rises ir cs.le (fun _ e => (g.2 e).trans less.le)
      have tip : A ∈ tips k F := mem_filter.mpr ⟨b,c.trans cs⟩
      obtain ⟨e,ob⟩ := lock A tip
      have n : x ∉ S := fun p => less.not_ge (g.2 p)
      obtain ⟨d,hd,nd,dv,hm⟩ := h.lower_one e n
      have l := ob d (mem_Ico.mpr ⟨ir.1.1 d hd,(g.2 hd).trans_lt less⟩) dv nd
      obtain ⟨C,mC,lt,u⟩ := (prevents_iff tip nd).mp l
      exact lt.ne ((same_degree (u.trans hm) ir (r.trim.1 C mC).1).trans cs)
    obtain ⟨z,hz,le⟩ := r.present.mp m
    exact ⟨(le.antisymm (minBound z hz)) ▸ hz,fun {y} => minBound y⟩

theorem solve_local {G : Collection} (e : solve k = some (x,G)) :
    (tips k G).Nonempty ∧ Locked k x G ∧
      ∀ S ∈ tips k G, IsIrreducibleCoveringSet S ∧ S.card = k ∧ IsGreatest (S : Set ℕ) x := by
  have cert := search_ok e
  exact ⟨cert.2.1,((endpoint cert.1).mp ((boundary cert.1).mp cert)).2,fun _ => cert.witness⟩

end Erdos1189.Transport
