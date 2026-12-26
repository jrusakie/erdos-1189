import Erdos1189.DcBinary

/-! The intended settings of private controls, including shared
reduction neighbours. -/
namespace Erdos1189.Dense.Dc.Data
open Finset
open scoped Classical
noncomputable section

variable (t : Data)

def InRange (v : BandSet) (i : ℕ) (x : Word) : Prop :=
  ∃ p ∈ t.F i, x p < t.d v p
def ShortDigits (i : ℕ) (x : Word) : Prop := ∀ j < t.J, x (t.B i j) < t.m i
def Narrow (v : BandSet) (x : Word) : Prop :=
  (∀ p ∈ t.E v, x p = 0) ∧
  ∀ i ∈ t.large v, ∀ p ∈ t.F i, x p < t.Dp p → x p < t.d v p

def LocalGoal (v : BandSet) (x : Word) : Prop :=
  x (t.G v) = 0 → (∀ i ∈ t.small v, t.InRange v i x) ∧
    (∀ i ∈ t.large v, t.ShortDigits i x) ∧ t.Narrow v x

variable {t} {v : BandSet} {i p j : ℕ} {k a : Key}

theorem Sound.key_ne (h : t.Sound) (hk : t.Used k) (ha : t.Used a) (n : k ≠ a) :
    t.key k ≠ t.key a := fun e => n (h.aux_inj hk ha e)

theorem Sound.prime_ne (h : t.Sound) (hk : t.Used k) (hp : p ∈ t.primes) :
    t.key k ≠ p := fun e => h.aux_free k hk (mem_union_right _ (e.symm ▸ hp))

theorem Sound.sm_can (h : t.Sound) (hv : v ∈ t.V) (hi : i ∈ t.small v) :
    Forces (t.smallStock v i) (fun x => x (t.G v) = 0 → t.InRange v i x) := by
  obtain ⟨len,cap⟩ := h.small_size v hv i hi
  obtain ⟨label,_,all⟩ := pair_surj (t.F i) (range (t.F i).card) (by simp)
  have used : t.Used (.small v i) := ⟨hv,hi⟩
  have ne : t.G v ≠ t.A v i := h.key_ne (k:=.gate v) hv used (by intro e; cases e)
  have gate := below_if ne (by omega) 0 (t.F i).card
  have branches (p : ℕ) (hp : p ∈ t.F i) :
      Forces (block {t.A v i,t.cp v p} (t.cp v p-1) +
        block {t.cp v p,p} (p-t.d v p)) (fun x => x (t.A v i) = label p → x p < t.d v p) := by
    have cp : t.Used (.localLeaf v p) := ⟨hv,mem_biUnion.mpr ⟨i,hi,hp⟩⟩
    have pp := prime_mem (leaf_mem (band_mem hv (small_mem.mp hi).1) hp)
    have a : t.A v i ≠ t.cp v p := h.key_ne used cp (by intro e; cases e)
    have b : t.cp v p ≠ p := h.prime_ne cp pp
    have az := zero_if a (by have := (cap p hp).1; omega) (label p)
    have top := below_if b (by have := h.prime_size p pp; omega) 0 (t.d v p)
    exact (az.both top).imp fun _ _ g m => g.2 (g.1 m)
  have q := Forces.sum (C:=fun p x => x (t.A v i) = label p → x p < t.d v p)
    (s:=t.F i) (U:=fun p => block {t.A v i,t.cp v p} (t.cp v p-1) +
      block {t.cp v p,p} (p-t.d v p)) branches
  refine (gate.both q).imp ?_
  rintro x _ ⟨a,b⟩ e
  obtain ⟨p,hp,eq⟩ := all _ (mem_range.mpr (a e))
  exact ⟨p,hp,b p hp eq.symm⟩

theorem Sound.lg_can (h : t.Sound) (hv : v ∈ t.V) (hi : i ∈ t.large v) :
    Forces (t.largeStock v i) (fun x => x (t.G v) = 0 → t.ShortDigits i x) := by
  have one (j : ℕ) (hj : j ∈ range t.J) : Forces
      (block {t.G v,t.B i j} (t.B i j-t.m i)) (fun x => x (t.G v) = 0 → x (t.B i j) < t.m i) := by
    have d : t.Used (.digit i j) := ⟨large_band hv hi,mem_range.mp hj⟩
    have ne : t.G v ≠ t.B i j := h.key_ne (k:=.gate v) hv d (by intro e; cases e)
    have pos := (h.large_size i (large_band hv hi)).2.2.1 j (mem_range.mp hj)
    exact below_if ne (by omega) _ _
  have g : Forces (t.largeStock v i) (fun x => ∀ j ∈ range t.J,
      x (t.G v) = 0 → x (t.B i j) < t.m i) :=
    Forces.sum (C:=fun j x => x (t.G v) = 0 → x (t.B i j) < t.m i) one
  exact g.imp fun _ _ e g j hj => e j (mem_range.mpr hj) g

def TrimGoal (t : Data) (v : BandSet) (p : ℕ) (x : Word) : Prop :=
  x (t.C v p) = 0 → if p ∈ t.E v then x p = 0 else x p < t.Dp p → x p < t.d v p

theorem Sound.trim_can (h : t.Sound) (hv : v ∈ t.V) (hp : p ∈ t.reduced v) :
    Forces (block {t.C v p,p} (t.reduction v p)) (t.TrimGoal v p) := by
  have used : t.Used (.direct v (t.C v p)) := ⟨hv,direct_mem hp⟩
  have ne : t.C v p ≠ p := h.prime_ne used (reduced_prime hv hp)
  unfold TrimGoal
  by_cases e : p ∈ t.E v
  · have := h.prime_size p (extra_prime hv e)
    simpa [reduction,e] using zero_if ne (by omega) 0
  simpa [reduction,e] using deny_slice ne 0 (t.d v p) (t.Dp p)

theorem Sound.dir_can (h : t.Sound) (hv : v ∈ t.V) :
    Forces (t.directStock v) (fun x => x (t.G v) = 0 → t.Narrow v x) := by
  have feed : Forces (∑ c ∈ t.direct v, block {t.G v,c} (c-1))
      (fun x => ∀ c ∈ t.direct v, x (t.G v) = 0 → x c = 0) := by
    refine Forces.sum (C:=fun c x => x (t.G v) = 0 → x c = 0) ?_
    intro c hc
    have ne : t.G v ≠ c :=
      h.key_ne (k:=.gate v) hv (a:=.direct v c) ⟨hv,hc⟩ (by intro e; cases e)
    exact zero_if ne (h.c_pos hv hc) _
  have trim : Forces (∑ p ∈ t.reduced v, block {t.C v p,p} (t.reduction v p))
      (fun x => ∀ p ∈ t.reduced v, t.TrimGoal v p x) :=
    Forces.sum (C:=t.TrimGoal v) (fun _ hp => h.trim_can hv hp)
  refine (feed.both trim).imp ?_
  rintro x _ ⟨f,g⟩ m
  have rule (p : ℕ) (hp : p ∈ t.reduced v) := g p hp (f _ (direct_mem hp) m)
  constructor
  · intro p hp
    simpa [hp] using rule _ (mem_union_left _ hp)
  intro i hi p hp lt
  by_cases l : t.d v p < t.Dp p
  · have k : p ∈ t.reduced v := mem_union_right _
      (mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,hp⟩,l⟩)
    have e := rule _ k
    rw [ite_eq_right (h.no_extra hv (large_mem.mp hi).1 hp)] at e
    exact e lt
  omega

theorem Sound.own_can (h : t.Sound) (hv : v ∈ t.V) :
    Forces (t.controls v) (t.LocalGoal v) := by
  have a : Forces (∑ i ∈ t.small v, t.smallStock v i)
      (fun x => ∀ i ∈ t.small v, x (t.G v) = 0 → t.InRange v i x) :=
    Forces.sum (C:=fun i x => x (t.G v) = 0 → t.InRange v i x) (fun _ hi => h.sm_can hv hi)
  have b : Forces (∑ i ∈ t.large v, t.largeStock v i)
      (fun x => ∀ i ∈ t.large v, x (t.G v) = 0 → t.ShortDigits i x) :=
    Forces.sum (C:=fun i x => x (t.G v) = 0 → t.ShortDigits i x) (fun _ hi => h.lg_can hv hi)
  exact ((a.both b).both (h.dir_can hv)).imp fun _ _ q e =>
    ⟨fun i hi => q.1.1 i hi e,fun i hi => q.1.2 i hi e,q.2 e⟩

end
end Erdos1189.Dense.Dc.Data
