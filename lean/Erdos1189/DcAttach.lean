import Erdos1189.DcKeys

/-! Local choices of control letters can be made before the prime word.
Here they are assembled into a single valid word. -/
namespace Erdos1189.Dense.Dc.Data
open Finset
open scoped Classical
noncomputable section

structure Arm where
  a : ℕ
  c : Word
  deriving Inhabited

structure Dial where
  z : ℕ
  arm : ℕ → Arm
  direct : Word
  deriving Inhabited

abbrev Digits := ℕ → Word
variable (t : Data)

def choices (q : BandSet → Dial) (b : Digits) : Key → ℕ
  | .gate v => (q v).z
  | .small v i => ((q v).arm i).a
  | .localLeaf v p => ((q v).arm (t.which p)).c p
  | .digit i j => b i j
  | .direct v c => (q v).direct c

def Letters (y : Word) : Prop := ∀ p ∈ t.primes, y p < p
def Legal (b : Digits) : Prop := ∀ i ∈ t.large t.bands, ∀ j < t.J, b i j < t.B i j
def CommonOK (s : Wire) (b : Digits) (y : Word) : Prop :=
  ∀ i ∈ t.large t.bands, ∀ p ∈ t.F i, ∀ j < t.J,
    y p ∈ openAt (s.common i p j) (t.B i j) p (b i j)

structure ArmOK (v : BandSet) (i : ℕ) (s : SmallInk) (z : ℕ) (a : Arm) (y : Word) : Prop where
  start : a.a ∈ openAt s.start (t.G v) (t.A v i) z
  latch : ∀ p ∈ t.F i, a.c p ∈ openAt (s.latch p) (t.A v i) (t.cp v p) a.a
  tip : ∀ p ∈ t.F i, y p ∈ openAt (s.tip p) (t.cp v p) p (a.c p)

structure Fine (g : BandSet → Ink) (w : Word) (v : BandSet) (s : LocalInk)
    (q : Dial) (b : Digits) (y : Word) : Prop where
  gate : q.z ∈ t.door g v w
  small : ∀ i ∈ t.small v, t.ArmOK v i (s.small i) q.z (q.arm i) y
  digit : ∀ i ∈ t.large v, ∀ j < t.J,
    b i j ∈ openAt (s.digit i j) (t.G v) (t.B i j) q.z
  feed : ∀ c ∈ t.direct v, q.direct c ∈ openAt (s.feed c) (t.G v) c q.z
  trim : ∀ p ∈ t.reduced v,
    y p ∈ openAt (s.trim p) (t.C v p) p (q.direct (t.C v p))

variable {t} {g : BandSet → Ink} {s : Wire} {q : BandSet → Dial} {b : Digits} {w y : Word}

theorem Sound.attach (ht : t.Sound) (mw : ∀ p ∈ t.M, w p < p)
    (legal : t.Legal b) (ly : t.Letters y) (common : t.CommonOK s b y)
    (fine : ∀ v ∈ t.V, t.Fine g w v (s.own v) (q v) b y) :
    ∃ x, Valid x ∧ Match t.M x w ∧ Match t.primes x y ∧
         Avoids (t.doorRows g) x ∧ Avoids (t.wireRows s) x := by
  have good : ∀ k, t.Used k → t.choices q b k < t.key k := by
    rintro (v|⟨v,i⟩|⟨v,p⟩|⟨i,j⟩|⟨v,c⟩) hk
    · exact (spare_mem.mp (fine v hk).gate).1
    · obtain ⟨hv,hi⟩ := hk
      exact openAt_lt ((fine v hv).small i hi).start
    · obtain ⟨hv,hp⟩ := hk
      obtain ⟨i,hi,m⟩ := mem_biUnion.mp hp
      rw [choices,ht.which_eq (band_mem hv (small_mem.mp hi).1) m]
      exact openAt_lt (((fine v hv).small i hi).latch p m)
    · exact legal i hk.1 j hk.2
    exact openAt_lt ((fine v hk.1).feed c hk.2)
  let x := t.weld w y (t.choices q b)
  obtain ⟨vx,mx,my,values⟩ := ht.weld_spec mw ly good
  have gate (v : BandSet) (hv : v ∈ t.V) : x (t.G v) = (q v).z :=
    values (.gate v) hv
  have addr (v : BandSet) (hv : v ∈ t.V) (i : ℕ) (hi : i ∈ t.small v) :
      x (t.A v i) = ((q v).arm i).a :=
    values (.small v i) ⟨hv,hi⟩
  have cp (v : BandSet) (hv : v ∈ t.V) (i : ℕ) (hi : i ∈ t.small v)
      (p : ℕ) (hp : p ∈ t.F i) : x (t.cp v p) = ((q v).arm i).c p := by
    have e := values (.localLeaf v p) ⟨hv,mem_biUnion.mpr ⟨i,hi,hp⟩⟩
    rw [choices,ht.which_eq (band_mem hv (small_mem.mp hi).1) hp] at e
    exact e
  have link (v : BandSet) (hv : v ∈ t.V) (c : ℕ) (hc : c ∈ t.direct v) :
      x c = (q v).direct c := values (.direct v c) ⟨hv,hc⟩
  have digit (i : ℕ) (hi : i ∈ t.large t.bands) (j : ℕ) (hj : j < t.J) :
      x (t.B i j) = b i j := values (.digit i j) ⟨hi,hj⟩
  have prime (p : ℕ) (hp : p ∈ t.primes) : x p = y p := my _ hp
  refine ⟨x,vx,mx,my,safe_gates mx ?_,avoid_add.mpr ⟨?_,?_⟩⟩
  · intro v hv
    rw [gate v hv]
    exact (fine v hv).gate
  · refine avoid_sum.mpr fun v hv => avoid_add.mpr ⟨avoid_add.mpr ⟨?_,?_⟩,avoid_add.mpr ⟨?_,?_⟩⟩
    · refine avoid_sum.mpr fun i hi => avoid_add.mpr ⟨?_,?_⟩
      · apply avoid_paint.mpr
        apply openAt_safe
        rw [gate v hv,addr v hv i hi]
        exact ((fine v hv).small i hi).start
      refine avoid_sum.mpr fun p hp => avoid_add.mpr ⟨avoid_paint.mpr ?_,avoid_paint.mpr ?_⟩
      · apply openAt_safe
        rw [addr v hv i hi,cp v hv i hi p hp]
        exact ((fine v hv).small i hi).latch p hp
      apply openAt_safe
      rw [cp v hv i hi p hp,prime p (prime_mem (leaf_mem (band_mem hv (small_mem.mp hi).1) hp))]
      exact ((fine v hv).small i hi).tip p hp
    · refine avoid_sum.mpr fun i hi => avoid_sum.mpr fun j hj => avoid_paint.mpr ?_
      apply openAt_safe
      rw [gate v hv,digit i (large_band hv hi) j (mem_range.mp hj)]
      exact (fine v hv).digit i hi j (mem_range.mp hj)
    · refine avoid_sum.mpr fun c hc => avoid_paint.mpr ?_
      apply openAt_safe
      rw [gate v hv,link v hv c hc]
      exact (fine v hv).feed c hc
    refine avoid_sum.mpr fun p hp => avoid_paint.mpr ?_
    apply openAt_safe
    rw [link v hv _ (direct_mem hp),prime p (reduced_prime hv hp)]
    exact (fine v hv).trim p hp
  refine avoid_sum.mpr fun i hi => avoid_sum.mpr fun p hp =>
    avoid_sum.mpr fun j hj => avoid_paint.mpr ?_
  apply openAt_safe
  rw [digit i hi j (mem_range.mp hj),prime p (prime_mem (leaf_mem (large_mem.mp hi).1 hp))]
  exact common i hi p hp j (mem_range.mp hj)

end
end Erdos1189.Dense.Dc.Data
