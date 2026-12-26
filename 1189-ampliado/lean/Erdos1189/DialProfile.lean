import Erdos1189.DialGrowth
namespace Erdos1189.Barrier.Dial
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
open Erdos1189.Box Erdos1189.Low
noncomputable section
open scoped Classical
variable {K R : Type} [Field K] [Field R] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {ξ : K} {P : Collection}

/-! The shorter positive witnesses cannot block this obstruction.
It persists after the iterated multiplicity cut. -/

open Transport Transport.Direct

theorem invertible (f : U ⊆ Sweep.stock k x) : (period U : FieldAt k) ≠ 0 := by
  intro e
  have d : period U ∣ period (Sweep.stock k x) := Finset.lcm_dvd fun _ m => divides_period (f m)
  obtain ⟨l,a⟩ := d
  apply permitted k x
  change (period (Sweep.stock k x) : FieldAt k) = 0
  rw [a,Nat.cast_mul,e,zero_mul]

theorem priced (q : p.Prime) (a : 7 ≤ p) (s : 2*p*p ≤ k) (v : 2*p*p ≤ x)
    (z : Positive k P) {W : Raw (FieldAt k)}
    (g : Profile.clears k r (free P) (Profile.recipient P) (Profile.core k x) W = true) :
    p-2 ≤ r := by
  have : Fact p.Prime := ⟨q⟩
  by_contra! e
  obtain ⟨f,m⟩ := survives_core q a s v z
  have h := Profile.contained k x
  obtain ⟨F,d⟩ := Profile.representable (free_down P) (Profile.core k x)
  have c := (Profile.clear_iff (Profile.recipients P) d).mp g
  let R := FieldAt k
  let _ : NeZero (period (hand p) : R) := ⟨invertible (f.trans h)⟩
  obtain ⟨ξ,η⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure R) (period (hand p))
  exact excludes η (fun i j => proper k x i (h j)) (different a) (moving a e) (incomplete a)
    ((card_le_card (proper_subset q a).1).trans ((small q a).trans s)) f ((d _ f).mp m)
    (algebraMap R _) c

theorem vouchers (y : 576 ≤ k) {V W : Raw (FieldAt k)} (t : Profile.pair k x r A P V W) :
    Nat.sqrt k / 8 ≤ r := by
  obtain ⟨p,q,a,s,b⟩ := measure y
  have v := size_lower (Profile.verify t).2.2.2.1
  obtain ⟨_,_,_,_,z,_,g⟩ := t
  exact b.trans (priced q a s (by omega) z g)

end
end Erdos1189.Barrier.Dial
