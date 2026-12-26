import Erdos1189.TapeEligibility
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}
open Erdos1189.Register

/-! Compile the two identities into zero tests on ordinary words. -/

variable (u : List ℕ) (r x : ℕ) (A : Mask) (W Q : Plain k) (R : Decorated k)

def quotation : Quote k := fun e => score W u e
def quotient : QuotientTable k := fun e c z => score R u (letters e c z)

def lifted := Register.fold W (fun _ n => stepBack r n) (fun _ _ b => b)

def debit := times (gate k x u.length A) (times (tally k u) R)

def cost := Register.fold (debit u x A R) (fun i _ => token i) (fun _ e c => (e,c,0))

def firstTest :=
  let Z := debit u x A R
  plus Z (minus (reletter Z (fun _ a => (a.1,a.2.1,0))))

def secondTest :=
  plus (plus (plus (lifted r W) (cost u x A R)) (times (faults k u) Q))
    (minus (atOrigin k))

theorem lifted_score (d : u.Nodup) (s : e.support ⊆ u.toFinset) :
    score (lifted r W) u e = amountDue r (quotation u W) e := by
  rw [lifted,fold_score _ _ _ _ d]
  exact due d s _ _

theorem debit_score (d : u.Nodup) (v : ∀ i ∈ u, 1 < i) (m : x ∈ u)
    (s : c ∈ opts token u) (e z : Index) :
    score (debit u x A R) u (letters e c z) = contribution u (rule k x A) (quotient u R) e c z := by
  have t := ((tokens d).mp s).1
  rw [debit,times_score,gate_score k t d m,times_score,tally_score k d v t,
    contribution,ite_mul,one_mul,zero_mul]
  rfl

theorem cost_score (d : u.Nodup) (v : ∀ i ∈ u, 1 < i) (m : x ∈ u) (e : Index) :
    score (cost u x A R) u e = response u (rule k x A) (quotient u R) e := by
  rw [cost,fold_score _ _ _ _ d,response]
  exact sum_congr rfl fun c h => debit_score u x A R d v m h e 0

theorem first_iff (d : u.Nodup) (v : ∀ i ∈ u, 1 < i) (m : x ∈ u) :
    zeroTest (firstTest u x A R) (alphabet r) u ↔
      constantAlong u r (rule k x A) (quotient u R) := by
  rw [triples _ d,constantAlong]
  refine forall_congr' fun e => forall_congr' fun _ => forall_congr' fun c =>
    forall_congr' fun s => forall_congr' fun z => forall_congr' fun _ => ?_
  unfold firstTest
  rw [plus_score,minus_score,reletter_score,←sub_eq_add_neg,sub_eq_zero,
    debit_score u x A R d v m s e z]
  exact iff_of_eq (congrArg (fun y => contribution u (rule k x A) (quotient u R) e c z = y)
    (debit_score u x A R d v m s e 0))

theorem second_iff (d : u.Nodup) (l : u.toFinset = stock k x) (m : x ∈ u) :
    zeroTest (secondTest u r x A W Q R) (power r) u ↔
      equation u r (rule k x A) (quotation u W) (quotation u Q) (quotient u R) := by
  have v : ∀ i ∈ u, 1 < i := fun i z => proper k x i (l ▸ List.mem_toFinset.mpr z)
  rw [singles _ d,equation]
  refine forall_congr' fun e => forall_congr' fun j => ?_
  have s := ((power_iff d).mp j).1
  rw [secondTest,plus_score,minus_score,←sub_eq_add_neg,sub_eq_zero,plus_score,plus_score,
    lifted_score u r W d s,cost_score u x A R d v m,times_score,fault_score d l s,target_score _ s]
  rfl

end
end Erdos1189.Tape
