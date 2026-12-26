import Erdos1189.Balance

/-! Binary arithmetic for checking a screen. Each of the two colours
may occur with a multiplicity at each representative. -/
namespace Erdos1189.Transport.Digits
open Finset Grid
abbrev Counts := ℕ → ℕ
variable {V S T U : Mask} {k d : ℕ} {R Q : Needs} {n a b : Counts}

def satisfies (V : Mask) (Q : Needs) (a : Counts) : Prop :=
  ∀ q ∈ Q, q.2 ≤ ∑ i ∈ V ∩ q.1, a i

def Fits (V : Mask) (n : Counts) (R Q : Needs) (k : ℕ) :=
  ∃ a b : Counts, (∀ i ∈ V, a i + b i = n i) ∧ (∑ i ∈ V, a i) = k ∧
    satisfies V R a ∧ satisfies V Q b

def bit (S : Mask) (i : ℕ) := if i ∈ S then 1 else 0
def twice (S : Mask) (a : Counts) : Counts := fun i => 2*a i + bit S i
def odd (V : Mask) (a : Counts) := V.filter (fun i => a i % 2 = 1)
def half (a : Counts) : Counts := fun i => a i / 2

def rest (S T : Mask) (n : Counts) : Counts := fun i => (n i - bit S i - bit T i)/2
def nextQ (S : Mask) (Q : Needs) := Q.image fun q =>
  (q.1,(q.2 - (S ∩ q.1).card + 1)/2)

theorem twice_odd (m : d ∈ V) (a : Counts) :
    twice (odd V a) (half a) d = a d := by
  simp only [twice,odd,half,bit,mem_filter,m,true_and]
  split <;> omega

theorem bit_sum (V S : Mask) : ∑ i ∈ V, bit S i = (S ∩ V).card := by
  have e : V.filter (· ∈ S) = S ∩ V := by ext; simp [and_comm]
  unfold bit
  rw [←sum_filter,e]
  simp

theorem twice_sum (V S : Mask) (a : Counts) :
    ∑ i ∈ V, twice S a i = 2 * ∑ i ∈ V, a i + (S ∩ V).card := by
  unfold twice
  rw [sum_add_distrib,←mul_sum,bit_sum]

theorem next_iff (s : S ⊆ V) :
    satisfies V (nextQ S Q) a ↔ satisfies V Q (twice S a) := by
  have aux (q : Need) : (q.2 - (S ∩ q.1).card + 1)/2 ≤ ∑ i ∈ V ∩ q.1, a i ↔
      q.2 ≤ ∑ i ∈ V ∩ q.1, twice S a i := by
    rw [twice_sum,←inter_assoc,inter_eq_left.mpr s]
    omega
  constructor
  · intro h q m
    exact (aux q).mp (h _ (mem_image_of_mem _ m))
  · intro h q m
    obtain ⟨p,hp,rfl⟩ := mem_image.mp m
    exact (aux p).mpr (h _ hp)

theorem sat_congr (e : ∀ i ∈ V, a i = b i) (h : satisfies V Q a) : satisfies V Q b := by
  intro q m
  rw [sum_congr rfl (fun i (p : i ∈ V ∩ q.1) => (e _ (mem_inter.mp p).1).symm)]
  exact h q m

def valid (V : Mask) (n : Counts) (k : ℕ) (S T : Mask) : Prop :=
  (∀ i ∈ V, n i = 2*rest S T n i + bit S i + bit T i) ∧
  k = 2*((k-S.card)/2) + S.card

instance (V n k S T) : Decidable (valid V n k S T) := by unfold valid; infer_instance

theorem halve : Fits V n R Q k ↔
    ∃ S ∈ V.powerset, ∃ T ∈ V.powerset, valid V n k S T ∧
      Fits V (rest S T n) (nextQ S R) (nextQ T Q) ((k-S.card)/2) := by
  constructor
  · rintro ⟨a,b,c,e,r,q⟩
    let S := odd V a
    let T := odd V b
    have s : S ⊆ V := filter_subset _ _
    have t : T ⊆ V := filter_subset _ _
    have w (i) (m : i ∈ V) : n i =
        2*half a i + bit S i + (2*half b i + bit T i) :=
      (c i m).symm.trans (congrArg₂ Nat.add (twice_odd m a).symm (twice_odd m b).symm)
    have v : (∑ i ∈ V, twice S (half a) i) = k :=
      (sum_congr rfl (fun _ m => twice_odd m a)).trans e
    rw [twice_sum,inter_eq_left.mpr s] at v
    refine ⟨S,mem_powerset.mpr s,T,mem_powerset.mpr t,⟨?_,by omega⟩,half a,half b,?_,by omega,
      (next_iff s).mpr (sat_congr (fun _ m => (twice_odd m a).symm) r),
      (next_iff t).mpr (sat_congr (fun _ m => (twice_odd m b).symm) q)⟩
    · intro i m
      have z := w i m
      unfold rest
      omega
    · intro i m
      have z := w i m
      unfold rest
      omega
  · rintro ⟨S,ms,T,mt,⟨v,z⟩,a,b,c,e,r,q⟩
    have s := mem_powerset.mp ms
    have t := mem_powerset.mp mt
    refine ⟨twice S a,twice T b,?_,?_,(next_iff s).mp r,(next_iff t).mp q⟩
    · intro i m
      have u := v i m
      have w := c i m
      unfold twice
      omega
    · rw [twice_sum,inter_eq_left.mpr s,e,z.symm]

end Erdos1189.Transport.Digits
