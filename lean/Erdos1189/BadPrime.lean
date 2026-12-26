import Erdos1189.LeafFailure
import Erdos1189.CyclicCapacity
/-! The period 72 obstruction. The binary elimination fails in
characteristic two, at every depth, for both versions of the test. -/
namespace Erdos1189.Camino
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase
open scoped Classical
variable {K Z : Type} [Field K] {L k m j n s i r z p q : ℕ} {a f : ℕ → ℕ} {U X Y : Finset ℕ}
    {u : List ℕ} {b c : Index} {ξ : K} {C : Col}

def negMark : ℕ → ℕ
  | 3 => 7 | 9 => 8 | 12 => 8 | 18 => 5 | 36 => 2 | 72 => 2 | _ => 0

def level : ℕ → ℕ
  | 3 => 3 | 9 => 3 | 6 => 2 | 18 => 2 | 4 => 1 | 12 => 1 | 36 => 1 | _ => 0

theorem enough : mass 2 9 (2^3) level negMark group := by
  unfold mass
  decide +kernel

theorem two (r : ℕ) :
    Modular.initial (ZMod 2) (Row.table group 10 r) 0 = false := by
  let A := AlgebraicClosure (ZMod 2)
  let _ : NeZero ((9 : ℕ) : ZMod 2) := ⟨by decide⟩
  obtain ⟨ξ,η⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A 9
  rw [Row.table,interval,Modular.initial,
    Modular.outside_over (algebraMap (ZMod 2) A) _ 72 (Modular.grid_ones (sort_nodup _ _))]
  exact spurious (n:=3) η (by decide) (by decide : Nat.Coprime 9 (2^3))
    (sort_nodup _ _) (by rw [sort_toFinset]; decide)
    (by rw [sort_toFinset]; exact enough) r

theorem none : ¬∃ S ⊆ group, S.card ≤ 10 ∧ Grid.Possible (range (period group)) S := by
  rintro ⟨S,h,_,w⟩
  obtain ⟨_,f,g⟩ := (Grid.period_iff valid h).mp w
  exact loses ⟨valid,f,fun x => by
    obtain ⟨d,v,r⟩ := g x
    exact ⟨d,h v,r⟩⟩

theorem prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

attribute [local instance] prime5

theorem five : Modular.initial (ZMod 5) (Row.table group 10 10) 0 = true := by
  exact (Modular.plain (ZMod 5) (Nat.pos_of_ne_zero (period_ne valid))
    (by rw [interval]; decide) (fun _ m => divides_period m)).mpr none

theorem wrong_prime :
    ¬ IsCoveringSet group ∧
    (∀ r, Modular.initial (ZMod 2) (Row.table group 10 r) 0 = false) ∧
    Modular.initial (ZMod 5) (Row.table group 10 10) 0 = true := ⟨loses,two,five⟩

end
end Erdos1189.Camino
