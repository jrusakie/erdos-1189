import Erdos1189.ShortWidth
namespace Erdos1189.Compression
open Erdos1189.Phase Finset Matrix Erdos1189.Register Erdos1189.Span Erdos1189.Tape Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {α β γ : Type} {S₀ : Type} [Fintype S₀]
variable {e c b z : Index} {P : Collection} {w : Quote k} {A S T C : Mask}

/-! Inverting the fault function requires only one remainder and
one count, not a general table of words. -/

variable {V : Type} [AddCommMonoid V]

theorem path_total (d : u.Nodup) (f : ℕ → α → V) (a : ℕ → α) (s : V) :
    path (fun i z t => t + f i z) a u s =
      s + ∑ i ∈ u.toFinset, f i (a i) := by
  induction u generalizing s with
  | nil => simp [path]
  | cons i u ih =>
    obtain ⟨q,y⟩ := List.nodup_cons.mp d
    rw [path,ih y,List.toFinset_cons,sum_insert (by simpa using q),add_assoc]

abbrev Tally (L n : ℕ) := ZMod L × ZMod (n+1)

def unit (L n i j : ℕ) : Tally L n :=
  (↑(j*(L/i)),if j ≠ 0 then 1 else 0)

def finish (k L n : ℕ) (g : Tally L n) : FieldAt k :=
  let v := L.primeFactors.filter (fun p => ¬component L p ∣ g.1.val)
  (((v.card + if k < g.2.val then 1 else 0 : ℕ) : FieldAt k))⁻¹

def reclaim (k L n : ℕ) [NeZero L] : Plain k :=
  walk (0 : Tally L n) (fun i z t => t + unit L n i z) (finish k L n)

theorem reclaim_size (k L n : ℕ) [NeZero L] : width (reclaim k L n) = L*(n+1) := by
  change Fintype.card (ZMod L × ZMod (n+1)) = L*(n+1)
  rw [Fintype.card_prod,ZMod.card,ZMod.card]

theorem bad_count (L y : ℕ) :
    (L.primeFactors.filter (fun p => ¬component L p ∣ y % L)) =
      (L.primeFactors.filter (fun p => ¬component L p ∣ y)) := by
  ext p
  simp only [mem_filter,Nat.dvd_iff_mod_eq_zero]
  rw [Nat.mod_mod_of_dvd _ (show component L p ∣ L from Nat.ordProj_dvd L p)]

theorem reclaim_score (k : ℕ) (d : u.Nodup) (s : e.support ⊆ u.toFinset)
    [NeZero (period u.toFinset)] :
    score (reclaim k (period u.toFinset) u.length) u e =
    (fault k u.toFinset e)⁻¹ := by
  let L := period u.toFinset
  have v : e.support.card < u.length+1 := Nat.lt_succ_of_le
    ((card_le_card s).trans (List.toFinset_card_le _))
  have g : (∑ i ∈ u.toFinset, unit L u.length i (e i)) =
      ((load L e : ZMod L),(e.support.card : ZMod (u.length+1))) := by
    apply Prod.ext
    · have h : load L e = ∑ i ∈ u.toFinset, e i * (L/i) :=
        Finsupp.sum_of_support_subset e s _ (by simp)
      simp [Prod.fst_sum,h,unit]
    simp only [Prod.snd_sum,unit]
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 1
    exact congrArg Finset.card (support_on s)
  rw [reclaim,walk_score,path_total d,zero_add,g]
  simp only [finish,ZMod.val_natCast,Nat.mod_eq_of_lt v,bad_count,fault,wrong,L]

end
end Erdos1189.Compression
