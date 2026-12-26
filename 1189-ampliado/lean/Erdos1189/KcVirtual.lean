import Erdos1189.KcData

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

open Dc.Data

variable (t : Dc.Data)

def oldKeys : Scope :=
  (t.V.image t.G) ∪
  (t.V.biUnion fun v => (t.small v).image (t.A v)) ∪
  (t.V.biUnion fun v => ((t.small v).biUnion t.F).image (t.cp v)) ∪
  ((t.large t.bands).biUnion fun i => (range t.J).image (t.B i)) ∪
  (t.V.biUnion t.direct)

theorem key_mem_old (k : Key) (u : t.Used k) : t.key k ∈ oldKeys t := by
  cases k with
  | gate v => exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_image_of_mem t.G u))))
  | small v i => exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_right _ (mem_biUnion.mpr ⟨v,u.1,mem_image_of_mem (t.A v) u.2⟩))))
  | localLeaf v p => exact mem_union_left _ (mem_union_left _
      (mem_union_right _ (mem_biUnion.mpr ⟨v,u.1,mem_image_of_mem (t.cp v) u.2⟩)))
  | digit i j => exact mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨i,u.1,mem_image_of_mem (t.B i) (mem_range.mpr u.2)⟩))
  | direct v c => exact mem_union_right _ (mem_biUnion.mpr ⟨v,u.1,u.2⟩)

def old : Scope := t.primes ∪ oldKeys t

def bound : ℕ := (old t).sup id + 2

def virtual (i : ℕ) : Scope := Ico (bound t + 3*i) (bound t + 3*i + 3)

def virtualM : Scope := markers t.V.card (virtual t)

def rename (T : Scope) : Scope := (T \ t.M) ∪ virtualM t

def copyData : Dc.Data := { t with
  l := t.V.card
  f := virtual t
  U := fun v S => (t.U v S).map (rename t) }

theorem higher {p : ℕ} (h : p ∈ virtualM t) : 2 ≤ p ∧ p ∉ old t := by
  obtain ⟨i,_,m⟩ := mem_biUnion.mp h
  have x := (mem_Ico.mp m).1
  unfold bound at x
  refine ⟨by omega,fun hp => ?_⟩
  have : p ≤ (old t).sup id := le_sup (f:=id) hp
  omega

theorem virtual_cycles : Markers t.V.card (virtual t) := by
  constructor
  · intro i _
    simp [virtual]
  intro i _ j _ ne
  refine disjoint_left.mpr fun p hi hj => ?_
  have := mem_Ico.mp hi
  have := mem_Ico.mp hj
  omega

theorem virtual_read (S : Scope) : Reads t.V.card (virtual t) (rename t S) := by
  intro i hi
  refine le_trans (le_trans (by decide : 2 ≤ 3) ((virtual_cycles t).1 i hi)) (card_le_card ?_)
  intro p hp
  exact mem_inter.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,hp⟩),hp⟩

variable {t} {a : Selector} {S T : Scope} {v : BandSet} {p : ℕ}

theorem Sound.outside (h : Sound t a) (hv : v ∈ t.V) (hs : S ∈ prefixes t.F v)
    (ht : T ∈ t.U v S) (hp : p ∈ T \ t.M) : p ∈ t.primes := by
  obtain ⟨hm,ne⟩ := mem_sdiff.mp hp
  rcases mem_union.mp ((h.reads _ hv _ hs _ ht).2.1 hm) with l|r
  · exact prime_mem (pref_leaves hv hs ((mem_union.mp l).resolve_right ne))
  exact extra_prime hv r

theorem Sound.copy (h : Sound t a) : (copyData t).Sound := by
  refine ⟨h.good,virtual_cycles t,?_,fun _ m => (higher t m).1,h.prime_size,?_,
    h.aux_inj,?_,h.distinct,h.inhabited,h.anti,h.extend,h.assemble,?_,?_,?_,h.ordered,
    h.extras_small,h.positive,h.gate_space,h.small_size,h.large_size,h.allowance,
    h.direct_size,h.loads⟩
  · exact (Nat.lt_two_pow_self (n:=t.V.card)).le
  · exact disjoint_left.mpr fun p m r => (higher t m).2 (mem_union_left _ r)
  · intro k hk bad
    rcases mem_union.mp bad with m|r
    · exact (higher t m).2 (mem_union_right _ (key_mem_old t k hk))
    exact h.aux_free k hk (mem_union_right _ r)
  · intro v hv S hs
    exact (Multiset.card_map _ _).trans (h.quota _ hv _ hs)
  · intro v hv S hs T ht
    obtain ⟨U,hu,rfl⟩ := Multiset.mem_map.mp ht
    obtain ⟨left,right,_⟩ := h.reads _ hv _ hs _ hu
    refine ⟨?_,?_,virtual_read t U⟩
    · intro p hp
      exact mem_union_left _ (mem_sdiff.mpr ⟨left hp,
        disjoint_right.mp h.apart (prime_mem (pref_leaves hv hs hp))⟩)
    intro p hp
    rcases mem_union.mp hp with x|y
    · obtain ⟨m,n⟩ := mem_sdiff.mp x
      rcases mem_union.mp (right m) with l|r
      · exact mem_union_left _ (mem_union_left _ ((mem_union.mp l).resolve_right n))
      exact mem_union_right _ r
    exact mem_union_left _ (mem_union_right _ y)
  intro v hv p hp
  obtain ⟨S,hs,T,ht,m⟩ := h.extras_used _ hv _ hp
  exact ⟨S,hs,rename t T,Multiset.mem_map.mpr ⟨T,ht,rfl⟩,
    mem_union_left _ (mem_sdiff.mpr ⟨m,disjoint_right.mp h.apart (extra_prime hv hp)⟩)⟩

end
end Erdos1189.Dense.Kc
