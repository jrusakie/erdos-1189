import Erdos1189.Layout

namespace Erdos1189.Supply
open Finset Box Box.Group
open scoped Classical
noncomputable section

variable {n : ℕ} {J I K L : Type}
  [Fintype J] [Fintype I] [Fintype K] [Fintype L]

structure Dimensions (g : Group J I) (n : ℕ) : Prop where
  width : Fintype.card I = n^39
  heads : Fintype.card J ≤ n^36
  count : Fintype.card (J × I) ≤ n^75
  head : n^40 < g.p ∧ g.p ≤ n^41
  branch : ∀ j, n^40 < g.q j ∧ g.q j ≤ n^41
  payload : ∀ i, n^70 < g.u i ∧ g.u i ≤ n^75

structure Sized (g : Group J I) (n : ℕ) : Prop extends Dimensions g n where
  pos : ∀ i, 0 < g.d i
  rooms : ∀ i, g.d i * g.u i ≤ n^100

def Allowed (n x : ℕ) := n^75 ≤ x ∧ 9600 * (x+1) ≤ n^100

theorem adjust_weights {a : ℕ} (hn : Rich n) (pa : Portfolio n a J I)
    (hi : a+1 ≤ 75) {x : ℕ} (hx : Allowed n x) :
    ∃ d : J × I → ℕ, (∀ i, 0 < d i ∧ d i * pa.u i ≤ n^100) ∧ ∑ i, d i = x+1 := by
  have pos (i : J × I) (_ : i ∈ univ) : 0 < n^100 / pa.u i := by
    obtain ⟨pr,_,le⟩ := mem_band.mp (pa.range i)
    exact Nat.div_pos (le.trans (hn.pow (by omega))) pr.pos
  have cap := le_of_mul_le_mul_left (hx.2.trans pa.capacity) (by decide : 0 < 9600)
  obtain ⟨d,h,s⟩ := vary univ _ pos (x+1)
    (by rw [card_univ]; exact (pa.count.trans hx.1).trans (Nat.le_succ _)) cap
  refine ⟨d,fun i => ?_,s⟩
  have hi := h i (mem_univ _)
  exact ⟨hi.1,(Nat.le_div_iff_mul_le (mem_band.mp (pa.range i)).1.pos).mp hi.2⟩

namespace Layout
variable (F : Layout n J I K L)
theorem west_dim (hn : Rich n) (d) : Dimensions (F.west d) n := by
  refine ⟨F.a.width,F.a.heads,F.a.count,F.sel_span.le _,fun j => F.sel_span.le _,fun i => ?_⟩
  have h := mem_band.mp (F.a.range i)
  exact ⟨h.2.1,h.2.2.trans (hn.pow (by decide))⟩

theorem east_dim (hn : Rich n) (e) : Dimensions (F.east e) n := by
  refine ⟨F.b.width,F.b.heads,F.b.count,F.sel_span.le _,fun j => F.sel_span.le _,fun i => ?_⟩
  have h := mem_band.mp (F.b.range i)
  exact ⟨(hn.pow (by decide : 70 ≤ 72)).trans_lt h.2.1,h.2.2.trans (hn.pow (by decide))⟩
end Layout

theorem Rich.mul {x y i j k : ℕ} (hn : Rich n) (a : x ≤ n^i) (b : y ≤ n^j)
    (eq : i+j ≤ k) : x*y ≤ n^k :=
  (Nat.mul_le_mul a b).trans ((pow_add n i j).symm.le.trans (hn.pow eq))

variable {g : Group J I} {h : Group K L}

theorem Sized.bound (a : Sized g n) (hn : Rich n) (i) : g.d i ≤ n^30 :=
  ((Nat.le_div_iff_mul_le ((pow_pos hn.positive _).trans (a.payload i).1)).mpr
    (a.rooms i)).trans (unit_bound hn (a.payload i).1.le)

theorem Dimensions.base_bound (a : Dimensions g n) (hn : Rich n) : g.base ≤ 4*n^150 := by
  have hq : (∑ j, (g.q j - (Fintype.card I + 1))) ≤ n^150 := by
    have le := sum_le_card_nsmul univ (fun j => g.q j - (Fintype.card I + 1)) (n^41)
      (fun j _ => (Nat.sub_le ..).trans (a.branch j).2)
    rw [card_univ,nsmul_eq_mul,Nat.cast_id] at le
    exact le.trans (hn.mul a.heads le_rfl (by decide))
  have hu : ∑ i, g.u i ≤ n^150 := by
    have le := sum_le_card_nsmul univ g.u (n^75) (fun i _ => (a.payload i).2)
    rw [card_univ,nsmul_eq_mul,Nat.cast_id] at le
    exact le.trans (hn.mul a.count le_rfl (by decide))
  have j := a.heads.trans (hn.pow (by decide : 36 ≤ 150))
  have p := a.head.2.trans (hn.pow (by decide : 41 ≤ 150))
  unfold Group.base
  omega

theorem Sized.ready (a : Sized g n) (hn : Rich n) : g.Ready (n^69) (n^60) := by
  have large := hn.large
  refine ⟨(a.heads.trans (hn.pow (by decide : 36 ≤ 40))).trans_lt a.head.1,fun j => ?_,
    a.pos,fun i => ?_,fun i => ?_⟩
  · rw [a.width]
    exact (hn.pow (by decide : 39 ≤ 40)).trans_lt (a.branch j).1
  · have := a.bound hn i
    have := a.pos i
    have := hn.absorb (by omega : 6 ≤ n) (by decide : 30 < 70)
    have := (a.payload i).1
    omega
  · have := hn.pow (by decide : 60 ≤ 69)
    have := hn.absorb (by omega : 4 ≤ n) (by decide : 69 < 70)
    have := (a.payload i).1
    omega

theorem compatible (a : Sized g n) (c : Sized h n) (hn : Rich n) :
    g.Compatible h (n^69) (n^60) := by
  refine ⟨a.ready hn,c.ready hn,pow_pos hn.positive _,
    fun i j => hn.mul (a.bound hn i) (c.bound hn j) le_rfl,?_⟩
  have sl : 4*(Fintype.card (J × I) + Fintype.card (K × L)) ≤ n^78 := by
    have := hn.large
    have := hn.absorb (by omega : 8 ≤ n) (by decide : 75 < 78)
    have := a.count
    have := c.count
    omega
  rw [← pow_add]
  exact hn.mul sl le_rfl le_rfl

end
end Erdos1189.Supply
