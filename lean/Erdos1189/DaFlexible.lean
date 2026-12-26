import Erdos1189.DaBalance

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

namespace Rig
variable {r : Rig} {d : Choice} {v w S T : Scope} {a p q i j : ℕ}

def step (r : Rig) := r.z.n^(300*r.z.D-1)

theorem Ready.step_pos (h : r.Ready) : 0 < r.step := pow_pos h.field.pos _

theorem Ready.flex (h : r.Ready) (hv : v ∈ r.paired) (hi : i ∈ v)
    (lo : r.step ≤ a) (up : a ≤ r.z.axis r.z.star v i - 1) :
    ∃ b : ℕ → ℕ,
      (∀ p ∈ r.z.F i, 0 < b p ∧ b p ≤ r.z.star v p) ∧
      (∃ p ∈ r.z.F i, ∀ q ∈ r.z.F i, r.z.star v q ≤ b p) ∧
      ∑ p ∈ r.z.F i, b p = a+1 := by
  obtain ⟨gv,_,lg⟩ := pair_mem hv
  obtain ⟨p,hp,top⟩ := h.valid.full.retained v gv i hi
  let L := fun q => if q = p then r.z.star v p else 1
  have bound (q) (hq : q ∈ r.z.F i) : L q ≤ r.z.star v q := by
    by_cases eq : q = p
    · simp [eq,L]
    simp only [L,ite_eq_right eq]
    exact (h.valid.full.offer.amounts _ gv _ hi _ hq).1
  have start : ∑ q ∈ r.z.F i, L q ≤ a+1 := by
    have e (q) (_ : q ∈ r.z.F i) :
        L q ≤ (if q = p then r.z.star v p else 0) + 1 := by unfold L; split <;> omega
    refine (sum_le_sum e).trans ?_
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left hp,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
    have big := (h.field.cap_trim h.valid.bpos h.valid.bsmall gv hi (lg i hi) hp).le
    have ix := in_bands gv hi
    have k : r.z.star v p ≤ r.z.n^(300*r.z.D-100) := big.trans
      ((h.field.allow_le ix (lg i hi) hp).trans (Nat.pow_le_pow_right h.field.pos (by omega)))
    have sz := h.band_card ix
    have ge := h.ge
    calc
      _ ≤ 2*r.z.n^(300*r.z.D-100) := by omega
      _ ≤ r.z.n^(300*r.z.D-100+1) := by
        rw [pow_succ']; exact Nat.mul_le_mul_right _ h.field.scale
      _ ≤ r.step := Nat.pow_le_pow_right h.field.pos (by omega)
      _ ≤ a+1 := by omega
  have pos := h.step_pos
  obtain ⟨b,hb,eq⟩ := fill_interval L bound start
    (show a+1 ≤ r.z.axis r.z.star v i by omega)
  refine ⟨b,?_,⟨p,hp,?_⟩,eq⟩
  · intro q hq
    refine ⟨lt_of_lt_of_le ?_ (hb q hq).1,(hb q hq).2⟩
    by_cases f : q = p
    · simpa [f,L] using (h.valid.full.offer.amounts _ gv _ hi _ hp).1
    simp [f,L]
  · have l : r.z.star v p ≤ b p := by simpa [L] using (hb p hp).1
    exact fun q hq => (top q hq).trans l

theorem Ready.vary (h : r.Ready) {x y : Scope → ℕ}
    (bounds : ∀ v ∈ r.paired, r.step ≤ x v ∧ x v ≤ r.leftMax v ∧
      r.step ≤ y v ∧ y v ≤ r.rightMax v) :
    ∃ d : Choice, r.Active d ∧ (∀ v ∈ r.z.V, v ∉ r.paired → d v = r.z.star v) ∧
      r.weightSum d = ∑ v ∈ r.paired, x v * y v := by
  let val := fun (v : Scope) (i : ℕ) => if i = headBand v then x v else y v
  have vals (v) (hv : v ∈ r.paired) (i) (hi : i ∈ v) :
      r.step ≤ val v i ∧ val v i ≤ r.z.axis r.z.star v i - 1 := by
    obtain ⟨a,b,c,e⟩ := bounds v hv
    have em := (ends hv).2.2.2
    have u : i ∈ ({headBand v,tailBand v} : Scope) := (congrArg (i ∈ ·) em).mp hi
    rcases mem_insert.mp u with rfl|u
    · simpa [val,leftMax] using And.intro a b
    obtain rfl := mem_singleton.mp u
    simpa [val,rightMax,(ends hv).2.2.1.symm] using And.intro c e
  choose! w a b e using fun v hv i hi => h.flex hv hi (vals v hv i hi).1 (vals v hv i hi).2
  let d : Choice := fun v => if v ∈ r.paired then fun p => w v (idx r.z.n p) p else r.z.star v
  have on (v) (hv : v ∈ r.paired) (i p) (hp : p ∈ r.z.F i) : d v p = w v i p := by
    simp [d,hv,h.field.index_eq hp]
  have off (v) (_ : v ∈ r.z.V) (hv : v ∉ r.paired) : d v = r.z.star v := by simp [d,hv]
  refine ⟨d,⟨h,⟨h.valid,⟨h.field,h.valid.bpos,h.valid.bsmall,?_⟩,?_⟩⟩,off,?_⟩
  · intro v hv i hi p hp
    by_cases u : v ∈ r.paired
    · rw [on _ u _ _ hp]
      exact a _ u _ hi _ hp
    · rw [off _ hv u]
      exact h.valid.full.offer.amounts _ hv _ hi _ hp
  · intro v hv i hi
    by_cases u : v ∈ r.paired
    · obtain ⟨p,hp,lim⟩ := b _ u _ hi
      exact ⟨p,hp,by rw [on _ u _ _ hp]; exact lim⟩
    rw [off _ hv u]
    exact h.valid.full.retained _ hv _ hi
  · apply sum_congr rfl
    intro v hv
    have ax (i) (hi : i ∈ v) : r.z.axis d v i = val v i+1 :=
      (sum_congr rfl (fun p hp => on _ hv i p hp)).trans (e v hv i hi)
    obtain ⟨u,t,ne,_⟩ := ends hv
    rw [Rig.share,endpoints hv,ax _ u,ax _ t]
    simp [val,ne.symm]

end Rig

end
end Erdos1189.Dense
