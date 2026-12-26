import Erdos1189.ExpandProbe

namespace Erdos1189.Transport
open Finset Grid
variable {A B D U : Mask} {d e k x : ℕ} {P N F : Collection}

def takePeak (k x : ℕ) (D : Mask) (h : (batch k D).Nonempty) :=
  promote k x (readOne (batch k D) h)

theorem new_peak (u : U ⊆ Icc 2 x) (r : Represents k x F)
    (e : wide k U P N = some D) (h : (batch k D).Nonempty) :
    takePeak k x D h ∈ basis F ∧ takePeak k x D h ∉ P ∧
    ((takePeak k x D h).card = k ∨ takePeak k x D h ∈ short k F) ∧
    (takePeak k x D h).card = (readOne (batch k D) h).card := by
  obtain ⟨⟨s,n,_⟩,_,_⟩ := wide_ok (pool_good u) e
  have v := pool_good (s.trans u)
  have ir := readOne_critical v h
  obtain ⟨m,c,w⟩ := batch_mem v (readOne_info h).1
  have g : Winner k x (readOne (batch k D) h) :=
    ⟨w,c,fun _ a => (mem_Icc.mp (u (s (m a)))).2⟩
  have l : takePeak k x D h ∈ basis F ∧ Leads (takePeak k x D h) (readOne (batch k D) h) :=
    climb_ok r g (le_refl _)
  have eq := same_degree l.2 ir (r.critical l.1).1
  refine ⟨l.1,fun t => n ⟨_,t,l.2.trans (sub_leads m)⟩,?_,eq⟩
  rcases (eq.le.trans c).eq_or_lt with q|q
  · exact Or.inl q
  exact Or.inr (mem_filter.mpr ⟨l.1,q⟩)

def harvest (k x : ℕ) (U : Mask) : ℕ → Collection → Collection → ℕ × Reply
  | 0,_,_ => (0,.dry)
  | f+1,P,N =>
    match wide k U P N with
    | none => (1,.closed P N)
    | some D =>
      if h : (batch k D).Nonempty then
        let B := takePeak k x D h
        if B.card = k then (1,.found B)
        else tick (harvest k x U f (insert B P) N)
      else tick (harvest k x U f P (insert D N))

def Certified (k x : ℕ) (U : Mask) : Reply → Prop
  | .dry => False
  | .found B => IsIrreducibleCoveringSet B ∧ B.card = k ∧ ∀ d ∈ B, d ≤ x
  | .closed P N => Positive k P ∧ Quiet k N ∧ Screen k U P N

noncomputable def leftToFind (k : ℕ) (U : Mask) (F P N : Collection) :=
  (short k F \ P).card + (edges k U \ N).card

theorem harvest_ok (u : U ⊆ Icc 2 x) (r : Represents k x F)
    (ps : P ⊆ short k F) (ns : N ⊆ edges k U) {f : ℕ}
    (big : leftToFind k U F P N < f) :
    Certified k x U (harvest k x U f P N).2 ∧
      (harvest k x U f P N).1 ≤ leftToFind k U F P N + 1 := by
  induction f generalizing P N with
  | zero => omega
  | succ f ih =>
    rw [harvest]
    cases e : wide k U P N with
    | none => exact ⟨⟨short_ok r ps,edges_quiet (pool_good u) ns,wide_none.mp e⟩,
        Nat.succ_le_succ (Nat.zero_le _)⟩
    | some D =>
      dsimp only
      split
      · rename_i h
        obtain ⟨b,n,z,_⟩ := new_peak u r e h
        split
        · exact ⟨⟨r.critical b,‹_›,(r.trim.1 _ b).2.2⟩,Nat.succ_le_succ (Nat.zero_le _)⟩
        · rename_i ne
          have a := z.resolve_left ne
          have less : leftToFind k U F (insert (takePeak k x D h) P) N <
              leftToFind k U F P N := Nat.add_lt_add_right (reduce_card a n) _
          obtain ⟨v,l⟩ := ih (insert_subset a ps) ns (by omega)
          exact ⟨v,Nat.succ_le_succ (l.trans less)⟩
      · rename_i no
        obtain ⟨a,n⟩ := new_edge (pool_good u) (short_ok r ps) e no
        have less : leftToFind k U F P (insert D N) < leftToFind k U F P N :=
          Nat.add_lt_add_left (reduce_card a n) _
        obtain ⟨v,l⟩ := ih ps (insert_subset a ns) (by omega)
        exact ⟨v,Nat.succ_le_succ (l.trans less)⟩

end Erdos1189.Transport
