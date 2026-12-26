import Erdos1189.PlacementRank
/-! Simultaneous shifts of degree two on the invariant quotient. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}

open Grid Phase
variable {L : ℕ} {ξ : K} {f g : Choice}


def Square (U : Mask) (b : Index) := b.support ⊆ U ∧ ∀ i, b i ≤ 1

def Short (U : Mask) (b : Index) := b.support ⊆ U ∧ ∀ i, b i ≤ 2

def Link (L : ℕ) (U : Mask) (b c : Index) :=
  Short U b ∧ Short U c ∧ load L b ≡ load L c [MOD L]

theorem together (s : Square U b) (t : Square U c) : Short U (b+c) := by
  refine ⟨by rw [plus_support]; exact union_subset s.1 t.1,fun i => ?_⟩
  rw [Finsupp.add_apply]
  exact Nat.add_le_add (s.2 i) (t.2 i)

theorem shift_fixed (s : Short u.toFinset b) {x : Chain K ↥(range L)}
    (l : x ∈ window K ↥(range L) k k u) :
    project L (bump k b x) ∈ fixedWindow K L k (k+1+1) u := by
  obtain ⟨w,f,t⟩ := l
  exact to_fixed ⟨w.shift s.1,by rw [atGround,ground_bump,f],
    fun i m => ((t i m).shift k b).mono (Nat.add_le_add_left (s.2 i) k)⟩

theorem same_power (h : IsPrimitiveRoot ξ L) (e : i ≡ j [MOD L]) :
    ξ ^ i = ξ ^ j := by
  have t : i % orderOf ξ = j % orderOf ξ := by rw [← h.eq_orderOf]; exact e
  rw [← pow_mod_orderOf, t, pow_mod_orderOf]

theorem all_active (a : U.card = k) (q : Placement L k U) : q.val.1 = U :=
  eq_of_subset_of_card_le q.property.inside (a.trans q.property.size.symm).le

def sample (L : ℕ) (ξ : K) (q : Placement L k U) (b : Index) :=
  weight q.val.1 (glyph L ξ q.val.1 q.val.2) b

theorem sample_ne (a : U.card = k) (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    (q : Placement L k U) (s : b.support ⊆ U) : sample L ξ q b ≠ 0 := by
  rw [sample,all_active a,weight,ite_eq_left s]
  apply prod_ne_zero_iff.mpr
  intro i m
  rw [glyph,ite_eq_left m]
  exact pow_ne_zero _ (letter_ne (h.ne_zero p.ne'))

theorem sample_add (ξ : K) (q : Placement L k U) (b c : Index) :
    sample L ξ q (b+c) = sample L ξ q b * sample L ξ q c := weight_add .. 

theorem read_shift (q : Placement L k U) (b : Index) (x : Chain K ↥(range L)) :
    rowRead L ξ q (bump k b x) = sample L ξ q b * rowRead L ξ q x :=
  test_bump q.property.size.le _ _ _

def symbol (L : ℕ) (ξ : K) (q : Placement L k U) (b c : Index) :=
  sample L ξ q b / sample L ξ q c

theorem symbol_related (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    (v : ∀ i ∈ U, i ∣ L) (e : Link L U b c)
    {q q' : Placement L k U} (g : Related q q') :
    symbol L ξ q b c = symbol L ξ q' b c := by
  obtain ⟨n,w,t,y⟩ := g
  have l : ∀ i ∈ q.val.1, i ∣ L := fun i m => v i (q.property.inside m)
  simp only [symbol,sample,t,y,shifted_weight p h l w,same_power h e.2.2]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ (h.ne_zero p.ne')))]

theorem rotate_shift (x : Chain K Z) :
    rotate L ξ n (bump k b x) =
      ((ξ ^ load L b) ^ n) • bump k b (rotate L ξ n x) := by
  induction x using build with
  | h0 => simp
  | add x y f g => simp only [map_add,f,g,smul_add]
  | mul t b l =>
    rw [map_smul,map_smul,map_smul,map_smul,rotate_cell,map_smul,bump_cell]
    split
    · rw [rotate_cell,load_add,pow_add,mul_pow]
      simp only [smul_smul]
      congr 1
      ring
    · simp

theorem symbol_action (p : 0 < L) (h : IsPrimitiveRoot ξ L)
    (a : U.card = k) (s : Link L U b c) (q : Placement L k U)
    (x : Chain K ↥(range L)) :
    rowRead L ξ q (project L (bump k b x)) =
      symbol L ξ q b c * rowRead L ξ q (project L (bump k c x)) := by
  rw [average h p,average h p,map_smul,map_smul,map_sum,map_sum,
    smul_eq_mul,smul_eq_mul,mul_left_comm (symbol ..)]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  rw [rotate_shift,rotate_shift,map_smul,map_smul,read_shift,read_shift,
    same_power h s.2.2,smul_eq_mul,smul_eq_mul,symbol]
  have z := sample_ne a p h q s.2.1.1
  field_simp

end
end Erdos1189.Fibre
