import Erdos1189.DcWire

/-! Disjointness and assembly of independently chosen coordinates. -/
namespace Erdos1189.Dense.Dc.Data
open Finset
open scoped Classical
noncomputable section

variable (t : Data)

def which (p : ℕ) :=
  if h : ∃ i ∈ t.bands, p ∈ t.F i then h.choose else 0

def weld (w y : Word) (a : Key → ℕ) (p : ℕ) : ℕ :=
  if h : ∃ k, t.Used k ∧ t.key k = p then a h.choose
  else if p ∈ t.M then w p else if p ∈ t.primes then y p else 0

variable {t} {v : BandSet} {i j p : ℕ} {S : Scope}

theorem band_mem (hv : v ∈ t.V) (hi : i ∈ v) : i ∈ t.bands :=
  mem_biUnion.mpr ⟨v,hv,hi⟩

theorem small_mem : i ∈ t.small v ↔ i ∈ v ∧ i ≤ 200 * t.D := mem_filter
theorem large_mem : i ∈ t.large v ↔ i ∈ v ∧ 200 * t.D < i := mem_filter

theorem large_band (hv : v ∈ t.V) (hi : i ∈ t.large v) : i ∈ t.large t.bands :=
  large_mem.mpr ⟨band_mem hv (large_mem.mp hi).1,(large_mem.mp hi).2⟩

theorem leaf_mem (hi : i ∈ t.bands) (hp : p ∈ t.F i) : p ∈ t.leaves :=
  mem_biUnion.mpr ⟨i,hi,hp⟩

theorem prime_mem (hp : p ∈ t.leaves) : p ∈ t.primes := mem_union_left _ hp

theorem extra_prime (hv : v ∈ t.V) (hp : p ∈ t.E v) : p ∈ t.primes :=
  mem_union_right _ (mem_biUnion.mpr ⟨v,hv,hp⟩)

theorem direct_mem (hp : p ∈ t.reduced v) : t.C v p ∈ t.direct v :=
  mem_image.mpr ⟨p,hp,rfl⟩

theorem big_leaf (hi : i ∈ t.large t.bands) (hp : p ∈ t.F i) :
    p ∈ (t.large t.bands).biUnion t.F := mem_biUnion.mpr ⟨i,hi,hp⟩

theorem reduced_prime (hv : v ∈ t.V) (hp : p ∈ t.reduced v) : p ∈ t.primes := by
  rcases mem_union.mp hp with he|hl
  · exact extra_prime hv he
  obtain ⟨i,hi,m⟩ := mem_biUnion.mp (mem_filter.mp hl).1
  exact prime_mem (leaf_mem (band_mem hv (large_mem.mp hi).1) m)

theorem pref_sub (hS : S ∈ prefixes t.F v) : S ⊆ v.biUnion t.F :=
  mem_powerset.mp (mem_filter.mp hS).1

theorem pref_leaves (hv : v ∈ t.V) (hS : S ∈ prefixes t.F v) : S ⊆ t.leaves := by
  intro p hp
  obtain ⟨i,hi,m⟩ := mem_biUnion.mp (pref_sub hS hp)
  exact leaf_mem (band_mem hv hi) m

theorem pref_point (hS : S ∈ prefixes t.F v) (hi : i ∈ v) :
    ∃ p ∈ t.F i, p ∈ S ∧ ∀ q ∈ t.F i, q ∈ S → q = p := by
  have hc := (mem_filter.mp hS).2 i hi
  obtain ⟨p,hp⟩ := card_eq_one.mp hc
  have e : p ∈ S ∩ t.F i := by rw [hp]; simp
  refine ⟨p,(mem_inter.mp e).2,(mem_inter.mp e).1,fun q hq h => ?_⟩
  have : q ∈ S ∩ t.F i := mem_inter.mpr ⟨h,hq⟩
  rwa [hp,mem_singleton] at this

theorem Sound.which_eq (h : t.Sound) (hi : i ∈ t.bands) (hp : p ∈ t.F i) :
    t.which p = i := by
  have a : ∃ j ∈ t.bands, p ∈ t.F j := ⟨i,hi,hp⟩
  rw [which,dite_eq_left a]
  by_contra hn
  exact disjoint_left.mp (h.distinct _ a.choose_spec.1 i hi hn) a.choose_spec.2 hp

theorem Sound.no_extra (h : t.Sound) (hv : v ∈ t.V) (hi : i ∈ v) (hp : p ∈ t.F i) :
    p ∉ t.E v :=
  disjoint_right.mp (h.ordered v hv v hv le_rfl) (mem_biUnion.mpr ⟨i,hi,hp⟩)

theorem Sound.ext_leaf (h : t.Sound) (hv : v ∈ t.V)
    (hi : i ∈ t.large t.bands) (hp : p ∈ t.F i) : p ∉ t.E v :=
  disjoint_right.mp (h.extras_small _ hv) (big_leaf hi hp)

theorem Sound.direct_pos (h : t.Sound) (hv : v ∈ t.V) (hp : p ∈ t.reduced v) :
    0 < t.reduction v p := by
  rw [reduction]
  split
  · have := h.prime_size p (reduced_prime hv hp)
    omega
  · rename_i he
    exact Nat.sub_pos_of_lt (mem_filter.mp ((mem_union.mp hp).resolve_left he)).2

theorem Sound.direct_lt (h : t.Sound) (hv : v ∈ t.V) (hp : p ∈ t.reduced v) :
    t.reduction v p < p := by
  rw [reduction]
  split
  · have := h.prime_size p (reduced_prime hv hp)
    omega
  · rename_i he
    obtain ⟨i,hi,m⟩ := mem_biUnion.mp (mem_filter.mp ((mem_union.mp hp).resolve_left he)).1
    have := ((h.large_size i (large_band hv hi)).2.2.2 p m).1
    have := Nat.le_mul_of_pos_left (t.Dp p) (show 0 < 8 * t.J by have := h.J_pos; omega)
    omega

theorem Sound.c_pos (h : t.Sound) (hv : v ∈ t.V) {c : ℕ} (hc : c ∈ t.direct v) :
    0 < c := Nat.lt_of_le_of_lt (Nat.zero_le _) (h.direct_size v hv c hc)

theorem Sound.weld_spec (h : t.Sound) {w y : Word} {a : Key → ℕ}
    (hw : ∀ p ∈ t.M, w p < p) (hy : ∀ p ∈ t.primes, y p < p)
    (ha : ∀ k, t.Used k → a k < t.key k) :
    Valid (t.weld w y a) ∧ Match t.M (t.weld w y a) w ∧
    Match t.primes (t.weld w y a) y ∧
    ∀ k, t.Used k → t.weld w y a (t.key k) = a k := by
  have off (p : ℕ) (hp : p ∈ t.M ∪ t.primes) : ¬∃ k, t.Used k ∧ t.key k = p := by
    rintro ⟨k,hk,rfl⟩
    exact h.aux_free k hk hp
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    rw [weld]
    split
    · rename_i a'
      exact (ha _ a'.choose_spec.1).trans_eq a'.choose_spec.2
    split
    · exact hw _ ‹_›
    split
    · exact hy _ ‹_›
    exact hp
  · intro p hp
    simp [weld,off p (mem_union_left _ hp),hp]
  · intro p hp
    simp [weld,off p (mem_union_right _ hp),hp,disjoint_right.mp h.apart hp]
  intro k hk
  have a' : ∃ j, t.Used j ∧ t.key j = t.key k := ⟨k,hk,rfl⟩
  have eq : a'.choose = k := h.aux_inj a'.choose_spec.1 hk a'.choose_spec.2
  simp [weld,a',eq]

end
end Erdos1189.Dense.Dc.Data
