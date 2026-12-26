import Erdos1189.Mail
import Erdos1189.Envelope
/-! Read counts, indexed by time of appearance of the prime, not by place value. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Real
variable {k n i m r p : ℕ} {u a b d : ℝ}
variable {f : ℕ → ℕ} {H S T : Finset ℕ}

def hits (f : ℕ → ℕ) (S : Finset ℕ) (p : ℕ) := (S.filter fun i => f i = p).card
def times (f : ℕ → ℕ) (n p : ℕ) := hits f (range n) p
def visits (f : ℕ → ℕ) (i : ℕ) : Item := (f i,times f i (f i))

theorem hits_mono (e : S ⊆ T) (f : ℕ → ℕ) (p : ℕ) : hits f S p ≤ hits f T p :=
  card_le_card (filter_subset_filter _ e)

theorem times_le (f : ℕ → ℕ) (n p : ℕ) : times f n p ≤ n :=
  (card_filter_le _ _).trans_eq (card_range _)

theorem times_next (f : ℕ → ℕ) (n : ℕ) :
    times f (n+1) (f n) = times f n (f n) + 1 := by
  simp [times,hits,range_add_one,filter_insert]

theorem times_else (h : f n ≠ p) : times f (n+1) p = times f n p := by
  simp [times,hits,range_add_one,filter_insert,h]

theorem visits_ne (h : n < m) (f : ℕ → ℕ) : visits f n ≠ visits f m := by
  rintro h'
  obtain ⟨e,z⟩ := Prod.mk.inj h'
  have l := hits_mono (range_mono (show n+1 ≤ m from h)) f (f n)
  change times f (n+1) (f n) ≤ times f m (f n) at l
  rw [times_next,e] at l
  rw [e] at z
  omega

theorem visits_inj (f : ℕ → ℕ) : Function.Injective (visits f) := by
  intro i j e
  exact le_antisymm (le_of_not_gt fun t => visits_ne t f e.symm)
    (le_of_not_gt fun t => visits_ne t f e)

def Route (k : ℕ) (f : ℕ → ℕ) (n : ℕ) :=
  (∀ i < n, (f i).Prime) ∧ bill (visits f) n ≤ k

theorem Route.short (h : Route k f n) : n ≤ k := by
  calc n = ∑ _i ∈ range n, 1 := by simp
       _ ≤ bill (visits f) n := sum_le_sum fun i m =>
         Nat.sub_pos_of_lt (h.1 i (mem_range.mp m)).one_lt
       _ ≤ k := h.2

theorem Route.fee (h : Route k f n) (v : i < n) :
    Refined.fee (visits f i) ≤ k :=
  (single_le_sum (f:=fun i => Refined.fee (visits f i)) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr v)).trans h.2

theorem Route.box (h : Route k f n) : InBox k (visits f) n :=
  ⟨fun _i v => mem_tags.mpr ⟨h.1 _ v,h.fee v,
    lt_of_le_of_lt (times_le _ _ _) (v.trans_le h.short)⟩,(visits_inj f).injOn,h.2⟩

theorem Route.label (h : Route k f n) (v : i < n) : f i ∈ range (k+2) := by
  have t : f i - 1 ≤ k := h.fee v
  exact mem_range.mpr (by omega)

theorem Route.prefix (h : Route k f n) (v : i ≤ n) : Route k f i :=
  ⟨fun _ t => h.1 _ (t.trans_le v),(sum_le_sum_of_subset_of_nonneg
    (range_mono v) (fun _ _ _ => Nat.zero_le _)).trans h.2⟩


def size (f : ℕ → ℕ) (n : ℕ) (K : Finset ℕ) :=
  ∏ p ∈ K, ((times f n p:ℝ)+1)

theorem size_split (g : p ∈ S) (f : ℕ → ℕ) (n : ℕ) :
    size f n S = size f n (S.erase p) * ((times f n p:ℝ)+1) :=
  (prod_erase_mul _ _ g).symm

theorem size_same (f : ℕ → ℕ) (n : ℕ) (S : Finset ℕ) :
    size f (n+1) (S.erase (f n)) = size f n (S.erase (f n)) :=
  prod_congr rfl fun _ m => by rw [times_else (mem_erase.mp m).1.symm]

theorem size_step (m : f n ∈ S) :
    size f (n+1) S = size f n S * exp (worth (visits f n)) := by
  rw [size_split m f (n+1),size_same,times_next,size_split m,worth,visits,
    Erdos1189BBMST.tauTerm,exp_log (by positivity)]
  push_cast
  field_simp
  ring

theorem Route.volume (h : Route k f n) :
    size f n (range (k+2)) = exp (stock (visits f) n) := by
  induction n with
  | zero => simp [size,stock,times,hits]
  | succ n ih =>
    rw [size_step (h.label (Nat.lt_succ_self _)),step_stock,exp_add,
      ih (h.prefix (Nat.le_succ n))]

end
end Erdos1189.Refined
