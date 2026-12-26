import Erdos1189.TapeResidual
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}
open Erdos1189.Register

/-! Each hit test uses one remainder, with the mark subtracted at
its own site. No product of moduli is used as a state space. -/

def offset (i : ℕ) (u : List ℕ) (j : ℕ) (a : Letter) : ZMod i :=
  ((a.2.2 * unitAt u j : ℕ) : ZMod i) -
    if j = i then ((a.2.1 - 1 : ℕ) : ZMod i) else 0

def sameClass (k : ℕ) (u : List ℕ) (i : ℕ) : Decorated k :=
  if f : 0 < i then
    let _ : NeZero i := ⟨f.ne'⟩
    remainder i (offset i u) (fun y => if y = 0 then 1 else 0)
  else Register.zero _ _

def used (k i : ℕ) : Decorated k :=
  allOf _ (fun j a => j = i → a.2.1 ≠ 0)

def presentAt (k : ℕ) (u : List ℕ) (i : ℕ) := times (used k i) (sameClass k u i)
def tally (k : ℕ) (u : List ℕ) := total (presentAt k u) u

theorem same_score (k : ℕ) (d : u.Nodup) (m : i ∈ u) (f : 0 < i) (e c z : Index) :
    score (sameClass k u i) u (letters e c z) =
    if serial u z ≡ c i - 1 [MOD i] then 1 else 0 := by
  have : NeZero i := ⟨f.ne'⟩
  have l : ∑ j ∈ u.toFinset, offset i u j (letters e c z j) =
      (serial u z : ZMod i) - ((c i - 1 : ℕ) : ZMod i) := by
    simp only [offset,letters,sum_sub_distrib,serial,Nat.cast_sum]
    rw [sum_ite_eq' _ i,ite_eq_left (List.mem_toFinset.mpr m)]
  simp only [sameClass,dite_eq_left f,remainder_score _ _ _ _ d,l,sub_eq_zero,
    ZMod.natCast_eq_natCast_iff]

theorem used_score (k : ℕ) (m : i ∈ u) (e c z : Index) :
    score (used k i) u (letters e c z) = if i ∈ c.support then 1 else 0 := by
  have h : (∀ j ∈ u, j = i → (letters e c z j).2.1 ≠ 0) ↔ i ∈ c.support := by
    rw [Finsupp.mem_support_iff]
    exact ⟨fun g => g _ m rfl,fun g j _ f => by subst j; exact g⟩
  simp only [used,all_score,h]

theorem tally_score (k : ℕ) (d : u.Nodup) (v : ∀ i ∈ u, 1 < i)
    (s : c.support ⊆ u.toFinset) (e z : Index) :
    score (tally k u) u (letters e c z) = hits k u c z := by
  have g : struck u c z =
      u.toFinset.filter (fun i => i ∈ c.support ∧ serial u z ≡ c i - 1 [MOD i]) := by
    ext i
    simp only [struck,mem_filter]
    exact ⟨fun h => ⟨s h.1,h⟩,fun h => h.2⟩
  rw [tally,total_score _ _ _ d,hits,g,←sum_boole]
  apply sum_congr rfl
  intro i m
  have y := List.mem_toFinset.mp m
  rw [presentAt,times_score,used_score k y,same_score k d y (Nat.zero_lt_of_lt (v i y))]
  split_ifs <;> simp_all

end
end Erdos1189.Tape
