import Erdos1189.Visits
/-! Prefixes of labels can be recorded solely by multiplicities. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Real
variable {k n i m r p : ℕ} {u a b d : ℝ}
variable {f : ℕ → ℕ} {H S T : Finset ℕ}

def blocks (f : ℕ → ℕ) (n : ℕ) (K : Finset ℕ) :=
  univ.image (fun z : (p : ↥K) → Fin (times f n p.val + 1) =>
    ∏ p : ↥K, p.val ^ (z p).val)

theorem blocks_size (f : ℕ → ℕ) (n : ℕ) (K : Finset ℕ) :
    ((blocks f n K).card : ℝ) ≤ size f n K := by
  refine (Nat.cast_le.mpr (card_image_le (s:=univ))).trans_eq ?_
  rw [card_univ,Fintype.card_pi,size,←prod_coe_sort K (fun p => (times f n p:ℝ)+1)]
  simp only [Nat.cast_prod,Fintype.card_fin,Nat.cast_add,Nat.cast_one]

theorem blocks_mem (h : S ⊆ range n) (v : ∀ i ∈ S, f i ∈ T) :
    ∏ i ∈ S, f i ∈ blocks f n T := by
  let z (p : ↥T) : Fin (times f n p.val+1) :=
    ⟨hits f S p.val,Nat.lt_succ_iff.mpr (hits_mono h _ _)⟩
  refine mem_image.mpr ⟨z,mem_univ _,?_⟩
  change ∏ p : ↥T, p.val ^ hits f S p.val = _
  rw [prod_coe_sort T (fun p => p ^ hits f S p)]
  have g := prod_fiberwise_of_maps_to' v id
  simp only [prod_const,id_eq] at g
  exact g

def bases (k : ℕ) (f : ℕ → ℕ) (n : ℕ) := blocks f n (range (k+2))
def plain (k : ℕ) (f : ℕ → ℕ) (n : ℕ) :=
  (blocks f n ((range (k+2)).erase (f n))).image fun x => x * (f n)^(times f n (f n)+1)

theorem Route.bases_size (h : Route k f n) :
    ((bases k f n).card : ℝ) ≤ exp (stock (visits f) n) :=
  (blocks_size _ _ _).trans_eq h.volume

theorem Route.plain_size (h : Route k f n) (v : i < n) :
    ((plain k f i).card : ℝ) ≤ exp (stock (visits f) i) / ((times f i (f i):ℝ)+1) := by
  rw [←(h.prefix v.le).volume,size_split (h.label v),mul_div_cancel_right₀ _ (by positivity)]
  exact (Nat.cast_le.mpr card_image_le).trans (blocks_size _ _ _)

theorem Route.bases_mem (h : Route k f n) (e : S ⊆ range n) :
    ∏ i ∈ S, f i ∈ bases k f n :=
  blocks_mem e fun _ m => h.label (mem_range.mp (e m))

theorem Route.plain_mem (h : Route k f n) (v : i < n) (e : S ⊆ range i)
    (u : ∀ j < i, f j = f i → j ∈ S) :
    (∏ j ∈ S, f j) * f i ∈ plain k f i := by
  let B := S.filter fun j => f j ≠ f i
  have y : ∏ j ∈ B, f j ∈ blocks f i ((range (k+2)).erase (f i)) :=
    blocks_mem ((filter_subset _ _).trans e) fun _ m =>
      mem_erase.mpr ⟨(mem_filter.mp m).2,(h.prefix v.le).label
        (mem_range.mp (e (mem_filter.mp m).1))⟩
  have q : (S.filter fun j => f j = f i) = ((range i).filter fun j => f j = f i) := by
    ext j
    simp only [mem_filter,mem_range]
    exact ⟨fun z => ⟨mem_range.mp (e z.1),z.2⟩,fun z => ⟨u j z.1 z.2,z.2⟩⟩
  have b : ∏ j ∈ S with f j = f i, f j = (f i)^(times f i (f i)) := by
    rw [prod_congr rfl (fun j m => show f j = f i from (mem_filter.mp m).2),q,prod_const]
    rfl
  have c := prod_filter_mul_prod_filter_not S (fun j => f j = f i) f
  rw [b] at c
  refine mem_image.mpr ⟨_,y,?_⟩
  rw [pow_succ,←c]
  unfold B
  ac_rfl

end
end Erdos1189.Refined
