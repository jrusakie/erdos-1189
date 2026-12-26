import Erdos1189.DaCaps

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

def room (n D : ℕ) (S : Scope) := n^(600*D) / volume S
def copies (d : Scope → ℕ → ℕ) (v S : Scope) := ∏ p ∈ S, d v p

structure Offering (n D b : ℕ) (V : Pattern) (F : ℕ → Scope) (d : Scope → ℕ → ℕ) : Prop where
  layer : Layer n D V F
  bpos : 2 ≤ b
  bsmall : b ≤ n
  amounts : ∀ v ∈ V, ∀ i ∈ v, ∀ p ∈ F i, 0 < d v p ∧ d v p ≤ cap n D b v p

variable {n D b i p : ℕ} {V : Pattern} {F : ℕ → Scope} {v S : Scope}
  {d : Scope → ℕ → ℕ}

namespace Layer
variable (h : Layer n D V F)
include h

theorem vol_bounds (hs : S ∈ prefixes F v) :
    n^(∑ i ∈ v, i) ≤ volume S ∧ volume S ≤ n^((∑ i ∈ v, i) + v.card) := by
  obtain ⟨u,hu,rfl⟩ := prefix_select hs
  rw [volume,prefix_prod h hu,← Finset.prod_pow_eq_pow_sum]
  have e : (∑ i ∈ v, i)+v.card = ∑ i ∈ v, (i+1) := by simp [sum_add_distrib]
  rw [e,←Finset.prod_pow_eq_pow_sum]
  exact ⟨prod_le_prod (fun i hi => (h.part (hu i hi)).1.1.le),
    prod_le_prod (fun i hi => (h.part (hu i hi)).1.2)⟩

theorem vol_pos (hs : S ∈ prefixes F v) : 0 < volume S :=
  (pow_pos h.pos _).trans_le (h.vol_bounds hs).1

theorem room_bounds (hv : v ∈ V) (hs : S ∈ prefixes F v) :
    n^100 ≤ room n D S ∧ room n D S ≤ n^(residual D v) ∧
    room n D S ≤ n^(200*D-100) ∧ n * room n D S ≤ n^(rank v) := by
  have E := h.good.residual _ hv
  obtain ⟨eq,_,lr,ld⟩ := h.good.residual_bounds hv
  obtain ⟨l,u⟩ := h.vol_bounds hs
  have hi : room n D S ≤ n^(residual D v) := by
    refine Nat.div_le_of_le_mul ?_
    rw [←eq,pow_add]
    exact Nat.mul_le_mul_right _ l
  refine ⟨?_,hi,hi.trans (Nat.pow_le_pow_right h.pos (by omega)),?_⟩
  · rw [room,Nat.le_div_iff_mul_le (h.vol_pos hs)]
    refine (Nat.mul_le_mul_left _ u).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right h.pos (by omega)
  · refine (Nat.mul_le_mul_left n hi).trans ?_
    rw [←pow_succ']
    exact Nat.pow_le_pow_right h.pos (by omega)

theorem room_lt (hv : v ∈ V) (hs : S ∈ prefixes F v) (hp : p ∈ S) :
    n * room n D S < p := by
  obtain ⟨i,hi,f⟩ := mem_biUnion.mp (prefix_sub hs hp)
  exact (h.room_bounds hv hs).2.2.2.trans_lt
    ((Nat.pow_le_pow_right h.pos (h.good.rank_le hv hi)).trans_lt (h.part f).1.1)

end Layer

theorem cap_offering (h : Layer n D V F) (hb : 2 ≤ b) (le : b ≤ n) :
    Offering n D b V F (cap n D b) :=
  ⟨h,hb,le,fun _ hv _ hi _ hp => ⟨h.cap_pos hb le hv hi hp,le_rfl⟩⟩

namespace Offering
variable (h : Offering n D b V F d)
include h

theorem positive (hv : v ∈ V) (hs : S ∈ prefixes F v) : 0 < copies d v S := by
  apply Finset.prod_pos
  intro p hp
  obtain ⟨i,hi,f⟩ := mem_biUnion.mp (prefix_sub hs hp)
  exact (h.amounts v hv i hi p f).1

theorem save (hv : v ∈ V) (hs : S ∈ prefixes F v) :
    b * (copies d v S * volume S) ≤ (b-1) * n^(600*D) := by
  obtain ⟨u,hu,rfl⟩ := prefix_select hs
  let f (i : ℕ) := d v (u i) * u i
  let g (i : ℕ) := n^(splitExp D v i)
  have e (i : ℕ) (hi : i ∈ v) : b*f i ≤ (b-1)*g i := by
    have le := (h.amounts _ hv _ hi _ (hu i hi)).2
    rw [h.layer.cap_eq _ _ (hu i hi)] at le
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le)).trans (units_bound ..)
  have eb (i : ℕ) (hi : i ∈ v) : f i ≤ g i := le_of_mul_le_mul_left
    ((e i hi).trans (Nat.mul_le_mul_right _ (Nat.sub_le b 1))) ((by decide : 0 < 2).trans_le h.bpos)
  rw [copies,volume,prefix_prod h.layer hu,prefix_prod h.layer hu,←prod_mul_distrib]
  have eg : ∏ i ∈ v, g i = n^(600*D) := by
    simp only [g,Finset.prod_pow_eq_pow_sum,h.layer.good.split_sum hv]
  rw [←eg]
  change b*(∏ i ∈ v, f i) ≤ _
  obtain ⟨i,hi⟩ := h.layer.good.nonempty hv
  rw [←mul_prod_erase _ f hi,←mul_prod_erase _ g hi,←mul_assoc b (f i),←mul_assoc (b-1) (g i)]
  exact Nat.mul_le_mul (e i hi) (prod_le_prod fun _ hj => eb _ (mem_of_mem_erase hj))

theorem enough (hv : v ∈ V) (hs : S ∈ prefixes F v) :
    (2*b)*copies d v S ≤ (2*b-1)*room n D S := by
  have := h.save hv hs
  have eq := Nat.mod_add_div (n^(600*D)) (volume S)
  have rem := Nat.mod_lt (n^(600*D)) (h.layer.vol_pos hs)
  have ub : b * copies d v S < (b-1)*(room n D S + 1) := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (volume S))
    rw [mul_assoc, mul_assoc (b-1), add_mul,one_mul,mul_comm (room ..)]
    refine this.trans_lt (Nat.mul_lt_mul_of_pos_left ?_ (by have := h.bpos; omega))
    unfold room
    omega
  have lo : 2*b ≤ room n D S := by
    have n2 := h.layer.scale
    calc
      _ ≤ n*n := Nat.mul_le_mul n2 h.bsmall
      _ ≤ n^100 := by rw [←sq]; exact Nat.pow_le_pow_right h.layer.pos (by decide)
      _ ≤ _ := (h.layer.room_bounds hv hs).1
  have bp := h.bpos
  rw [mul_add,mul_one,Nat.sub_mul,one_mul] at ub
  have br : room n D S ≤ b * room n D S := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.sub_mul,one_mul,mul_assoc 2 b (copies ..),mul_assoc 2 b (room ..)]
  omega

theorem fit (hv : v ∈ V) (hs : S ∈ prefixes F v) : copies d v S ≤ room n D S := by
  apply le_of_mul_le_mul_left _ (by have := h.bpos; omega : 0 < 2*b)
  exact (h.enough hv hs).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

end Offering

end
end Erdos1189.Dense
