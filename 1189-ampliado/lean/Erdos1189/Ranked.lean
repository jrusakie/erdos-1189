import Erdos1189.Items
/-! An actual finite order and the full-item endpoint before the crossing.
Partial interpolation only takes place at one item. -/
namespace Erdos1189.Refined
open Finset
open scoped Classical
noncomputable section
open Erdos1189BBMST
variable {p t s k n j i : ℕ} {a b d : ℝ}

def ranking (k : ℕ) :=
  (tags k).toList.mergeSort (fun i j => decide (speed j ≤ speed i))

def greedy (k : ℕ) (n : ℕ) : Item := (ranking k).getD n (2,0)

theorem greedy_at (h : i < (ranking k).length) : greedy k i = (ranking k)[i] :=
  List.getD_eq_getElem _ _ h

theorem ranked_iff {z : Item} : z ∈ ranking k ↔ z ∈ tags k := by
  simp only [ranking,List.mem_mergeSort,mem_toList]

theorem greedy_mem (h : i < (ranking k).length) : greedy k i ∈ tags k :=
  ranked_iff.mp (by rw [greedy_at h]; exact List.getElem_mem _)

theorem greedy_injective (t : n ≤ (ranking k).length) :
    Set.InjOn (greedy k) (↑(range n)) := by
  intro i hi j hj q
  have d : (ranking k).Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_toList _)
  rw [greedy_at ((mem_range.mp hi).trans_le t),greedy_at ((mem_range.mp hj).trans_le t)] at q
  exact d.getElem_inj_iff.mp q

theorem greedy_order (h : i < j) (t : j < (ranking k).length) :
    speed (greedy k j) ≤ speed (greedy k i) := by
  have e : (ranking k).Pairwise (fun i j => speed j ≤ speed i) := by
    have g := List.pairwise_mergeSort (le:=fun i j : Item => decide (speed j ≤ speed i))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ a b => b.trans a)
      (by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => le_total _ _)
      (tags k).toList
    simpa only [ranking,decide_eq_true_eq] using g
  rw [greedy_at t,greedy_at (h.trans t)]
  exact List.pairwise_iff_getElem.mp e _ _ _ _ h

theorem greedy_all (k : ℕ) :
    portfolio (greedy k) (ranking k).length = tags k := by
  ext z
  constructor
  · intro m
    obtain ⟨i,u,rfl⟩ := mem_image.mp m
    exact greedy_mem (mem_range.mp u)
  · intro m
    obtain ⟨i,h,e⟩ := List.mem_iff_getElem.mp (ranked_iff.mpr m)
    exact mem_image.mpr ⟨i,mem_range.mpr h,(greedy_at h).trans e⟩

theorem binary_room (k : ℕ) :
    k ≤ bill (greedy k) (ranking k).length := by
  let f : ℕ → Item := fun t => (2,t)
  have s : (range k).image f ⊆ tags k := by
    intro z m
    obtain ⟨i,u,rfl⟩ := mem_image.mp m
    have hi := mem_range.mp u
    exact mem_tags.mpr ⟨Nat.prime_two,show 1 ≤ k by omega,hi⟩
  have h : Set.InjOn f (↑(range k)) := fun i _ j _ q => congrArg Prod.snd q
  have r : ∑ i ∈ (range k).image f, fee i = k := by simp [sum_image h,f,fee]
  have z : ∑ i ∈ tags k, fee i = bill (greedy k) (ranking k).length := by
    rw [←greedy_all k,portfolio,sum_image (greedy_injective le_rfl)]
    rfl
  exact r.ge.trans ((sum_le_sum_of_subset_of_nonneg s (by intros; omega)).trans_eq z)

def crossing (k : ℕ) := Nat.find (show ∃ n, k ≤ bill (greedy k) n from ⟨_,binary_room k⟩)
def span (k : ℕ) := crossing k - 1
def selected (k : ℕ) := portfolio (greedy k) (span k)
def price (k : ℕ) := speed (greedy k (span k))
def radius (k : ℕ) := 1 / price k
def J (k : ℕ) := surface k (price k) (selected k) weight speed / 2

theorem crossing_le (k : ℕ) : crossing k ≤ (ranking k).length :=
  Nat.find_min' _ (binary_room k)

theorem range_full (k : ℕ) : k ≤ bill (greedy k) (crossing k) :=
  Nat.find_spec (show ∃ n, k ≤ bill (greedy k) n from ⟨_,binary_room k⟩)

theorem cross_pos (h : 0 < k) : 0 < crossing k := by
  have t := range_full k
  by_contra! e
  rw [Nat.eq_zero_of_le_zero e] at t
  simp [bill] at t
  omega

theorem succ_span (h : 0 < k) : span k + 1 = crossing k :=
  Nat.sub_add_cancel (cross_pos h)

theorem span_lt (h : 0 < k) : span k < (ranking k).length :=
  (succ_span h).trans_le (crossing_le k)


theorem span_small (h : 0 < k) : bill (greedy k) (span k) < k :=
  lt_of_not_ge (Nat.find_min (show ∃ n, k ≤ bill (greedy k) n from ⟨_,binary_room k⟩)
    (show span k < crossing k from (succ_span h).le))

theorem greedy_prime (h : 0 < k) (l : i ≤ span k) : (greedy k i).1.Prime :=
  (mem_tags.mp (greedy_mem (l.trans_lt (span_lt h)))).1

theorem price_pos (h : 0 < k) : 0 < price k := speed_pos (greedy_prime h le_rfl)

theorem radius_pos (h : 0 < k) : 0 < radius k := one_div_pos.mpr (price_pos h)

theorem rev_radius (k : ℕ) : 1 / radius k = price k := by simp [radius]

theorem dominates (h : 0 < k) (l : i ≤ span k) :
    price k ≤ speed (greedy k i) := by
  rcases l.eq_or_lt with rfl|u
  · exact le_rfl
  exact greedy_order u (span_lt h)

theorem rapid {z : Item} (m : z ∈ tags k)
    (t : speed (greedy k i) < speed z) :
    ∃ j < i, greedy k j = z := by
  rw [←greedy_all k] at m
  obtain ⟨j,l,rfl⟩ := mem_image.mp m
  refine ⟨j,?_,rfl⟩
  rcases lt_trichotomy j i with u|u|u
  · exact u
  · exact (t.ne (congrArg (fun x => speed (greedy k x)) u.symm)).elim
  exact (t.not_ge (greedy_order u (mem_range.mp l))).elim

end
end Erdos1189.Refined
