import Erdos1189.Walls

/-! An adaptive alternative to building the complete divisibility basis.
The decision at one height yields either a witness or a two-sided proof.
Its number of outer probes is bounded in terms of actual boundary sizes.
Neither boundary is an input. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A U : Mask} {k x : ℕ} {P N F : Collection}

inductive Reply
  | dry
  | found (A : Mask)
  | closed (P N : Collection)

def tick (r : ℕ × Reply) : ℕ × Reply := (r.1+1,r.2)

def ask (k x : ℕ) (U : Mask) : ℕ → Collection → Collection → ℕ × Reply
  | 0,_,_ => (0,.dry)
  | f+1,P,N =>
    match probe k U P N with
    | none => (1,.closed P N)
    | some A =>
      if Wins k A then
        let B := promote k x A
        if B.card = k then (1,.found B)
        else tick (ask k x U f (insert B P) N)
      else tick (ask k x U f P (insert A N))

def Certain (k x : ℕ) (U : Mask) : Reply → Prop
  | .dry => False
  | .found B => IsIrreducibleCoveringSet B ∧ B.card = k ∧ ∀ d ∈ B, d ≤ x
  | .closed P N => Positive k P ∧ Negative N ∧ Screen k U P N

theorem ask_ok (h : U ⊆ Icc 2 x) (r : Represents k x F)
    (ps : P ⊆ short k F) (ns : N ⊆ walls k U) {f : ℕ}
    (big : remaining k U F P N < f) :
    Certain k x U (ask k x U f P N).2 ∧
      (ask k x U f P N).1 ≤ remaining k U F P N + 1 := by
  induction f generalizing P N with
  | zero => omega
  | succ f ih =>
    rw [ask]
    cases e : probe k U P N with
    | none =>
      exact ⟨⟨short_ok r ps,walls_ok h ns,probe_none.mp e⟩,Nat.succ_le_succ (Nat.zero_le _)⟩
    | some A =>
      dsimp only
      split
      · rename_i win
        obtain ⟨b,n,z⟩ := discover_win h r e win
        split
        · exact ⟨⟨r.critical b,‹_›,(r.trim.1 _ b).2.2⟩,Nat.succ_le_succ (Nat.zero_le _)⟩
        · rename_i ne
          have a := z.resolve_left ne
          have less : remaining k U F (insert (promote k x A) P) N <
              remaining k U F P N := Nat.add_lt_add_right (reduce_card a n) _
          obtain ⟨v,l⟩ := ih (insert_subset a ps) ns (by omega)
          exact ⟨v,Nat.succ_le_succ (l.trans less)⟩
      · rename_i no
        obtain ⟨a,n⟩ := discover_loss h (short_ok r ps) e no
        have less : remaining k U F P (insert A N) < remaining k U F P N :=
          Nat.add_lt_add_left (reduce_card a n) _
        obtain ⟨v,l⟩ := ih ps (insert_subset a ns) (by omega)
        exact ⟨v,Nat.succ_le_succ (l.trans less)⟩

def adaptive (k x : ℕ) (U : Mask) := ask k x U (2^x + 2^U.card + 1) ∅ ∅

theorem adaptive_ok (h : U ⊆ Icc 2 x) (r : Represents k x F) :
    Certain k x U (adaptive k x U).2 ∧
    (adaptive k x U).1 ≤ (short k F).card + (walls k U).card + 1 := by
  have bound : short k F ⊆ (Icc 2 x).powerset := by
    intro A m
    obtain ⟨w,_,v⟩ := r.trim.1 _ (mem_filter.mp m).1
    exact mem_powerset.mpr (fun d hd => mem_Icc.mpr ⟨w.1 _ hd,v _ hd⟩)
  have size := card_le_card bound
  rw [card_powerset,Nat.card_Icc] at size
  have m : (short k F).card ≤ 2^x := size.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have sub : walls k U ⊆ U.powerset :=
    fun _ e => mem_powerset.mpr (mem_powersetCard.mp (mem_filter.mp e).1).1
  have v := card_le_card sub
  rw [card_powerset] at v
  have big : remaining k U F ∅ ∅ < 2^x + 2^U.card + 1 := by
    simp only [remaining,sdiff_empty]
    omega
  simpa only [adaptive,remaining,sdiff_empty] using ask_ok h r (empty_subset _) (empty_subset _) big

def existsAt (k x : ℕ) : Bool :=
  match (adaptive k x (pool x)).2 with
  | .found _ => true
  | _ => false

theorem existsAt_iff :
    existsAt k x = true ↔ ∃ z ∈ largestModulus k, z ≤ x := by
  have h := (adaptive_ok (U:=pool x) (filter_subset _ _) (at_top k x)).1
  unfold existsAt
  cases e : (adaptive k x (pool x)).2 with
  | dry => rw [e] at h; exact False.elim h
  | found B =>
    rw [e] at h
    obtain ⟨ir,c,b⟩ := h
    have g := isGreatest_max' B ir.1.nonempty
    exact ⟨fun _ => ⟨_,⟨B,ir,c,g⟩,b _ g.1⟩,fun _ => rfl⟩
  | closed P N =>
    rw [e] at h
    obtain ⟨p,n,s⟩ := h
    constructor
    · simp
    · rintro ⟨z,⟨A,i,c,g⟩,l⟩
      exact False.elim (screen_sound p n s i c (pool_mem i (fun _ m => (g.2 m).trans l)))

theorem bracket : IsLeast (largestModulus k) x ↔
    existsAt k x = true ∧ existsAt k (x-1) = false := by
  rw [← Bool.not_eq_true,existsAt_iff,existsAt_iff]
  constructor
  · rintro ⟨m,l⟩
    refine ⟨⟨_,m,le_rfl⟩,?_⟩
    rintro ⟨z,b,h⟩
    have := l b
    have := size_lower b
    omega
  · rintro ⟨⟨z,b,h⟩,n⟩
    have low (y) (m : y ∈ largestModulus k) : x ≤ y := by
      by_contra! less
      exact n ⟨y,m,by omega⟩
    exact ⟨h.antisymm (low _ b) ▸ b,fun {y} => low y⟩

end Erdos1189.Transport
