import Erdos1189.Boundaries

/-! Learn a short certificate from one successful transfer.
A failed transfer contributes no additional conditions to the output. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C D U S T : Mask} {k x : ℕ} {P F : Collection}

def heard (k : ℕ) (U : Mask) (P : Collection) : Collection :=
  (maxima U P).filter fun D => k ≤ D.card ∧ (batch k D).Nonempty

theorem silent : ¬(heard k U P).Nonempty ↔ blank k U P := by
  constructor
  · intro l D m q h
    exact l ⟨D,mem_filter.mpr ⟨m,q,h⟩⟩
  · rintro b ⟨D,m⟩
    obtain ⟨d,q,r⟩ := mem_filter.mp m
    exact b _ d q r

def listen (k x : ℕ) (U : Mask) (P : Collection) (h : (heard k U P).Nonempty) :=
  takePeak k x (readOne (heard k U P) h) (mem_filter.mp (readOne_info h).1).2.2

theorem listen_ok (u : U ⊆ Icc 2 x) (r : Represents k x F)
    (h : (heard k U P).Nonempty) :
    listen k x U P h ∈ basis F ∧ listen k x U P h ∉ P ∧
    ( (listen k x U P h).card = k ∨ listen k x U P h ∈ short k F ) := by
  let D := readOne (heard k U P) h
  obtain ⟨m,_,b⟩ := mem_filter.mp (show D ∈ heard k U P from (readOne_info h).1)
  obtain ⟨s,n,_⟩ := mem_maxima.mp m
  have v := pool_good (s.trans u)
  obtain ⟨t,c,w⟩ := batch_mem v (readOne_info b).1
  have g : Winner k x (readOne (batch k D) b) :=
    ⟨w,c,fun _ a => (mem_Icc.mp (u (s (t a)))).2⟩
  have l : listen k x U P h ∈ basis F ∧ Leads (listen k x U P h) (readOne (batch k D) b) :=
    climb_ok r g (le_refl _)
  refine ⟨l.1,fun e => n ⟨_,e,l.2.trans (sub_leads t)⟩,?_⟩
  rcases (l.2.card.trans c).eq_or_lt with q|q
  · exact Or.inl q
  exact Or.inr (mem_filter.mpr ⟨l.1,q⟩)

def volume (P : Collection) := 2 ^ ∑ C ∈ P, weight C

theorem volume_le (s : P ⊆ F) : volume P ≤ volume F :=
  Nat.pow_le_pow_right (by decide) (sum_le_sum_of_subset_of_nonneg s fun _ _ _ => Nat.zero_le _)

theorem volume_cap (h : ∀ C ∈ P, IsIrreducibleCoveringSet C) :
    volume P ≤ 2 ^ (∑ C ∈ P, C.card)^2 := by
  apply Nat.pow_le_pow_right (by decide)
  rw [sq,Finset.sum_mul]
  apply sum_le_sum
  intro C m
  have p := at_least_five (h _ m)
  have le : C.card ≤ ∑ A ∈ P, A.card := single_le_sum (f:=fun A => A.card)
    (fun _ _ => Nat.zero_le _) m
  refine le_trans ?_ (Nat.mul_le_mul_left _ le)
  unfold weight
  rw [show C.card = C.card-1+1 from by omega] -- also in subtractions
  simp only [Nat.add_sub_cancel]
  rw [Nat.add_mul,one_mul,Nat.mul_add,mul_one]
  omega

theorem maxima_bound (u : U ⊆ Icc 2 x) (r : Represents k x F) (s : P ⊆ short k F) :
    (maxima U P).card ≤ volume P :=
  (card_filter_le _ _).trans (regions_bound (pool_good u)
    fun _ m => r.critical (mem_filter.mp (s m)).1)

end Erdos1189.Transport
