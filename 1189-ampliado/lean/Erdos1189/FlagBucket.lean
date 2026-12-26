import Erdos1189.FlagCover
namespace Erdos1189.Flags
open Finset Matrix Erdos1189.Register Erdos1189.Rotation
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ} {u v w : List ℕ}
    {S T U D A B : Finset ℕ} {a z : ℕ → ℕ}
    {M : Machine K ℕ}

/-! Each bucket keeps a single optimal representative, even in a tie.
Only occupied buckets have to be considered. -/

variable {α β : Type} {price : α → ℚ} {key : α → β} {pool : Finset α} {y t : α}

def least (price : α → ℚ) (pool : Finset α) :=
  (Selective.order price pool.toList).head?

theorem some_least (price : α → ℚ) (h : y ∈ pool) : ∃ z, least price pool = some z := by
  have t : y ∈ Selective.order price pool.toList :=
    List.mem_mergeSort.mpr (mem_toList.mpr h)
  rw [least]
  cases e : Selective.order price pool.toList with
  | nil => exact False.elim (List.not_mem_nil (e ▸ t : y ∈ ([] : List α)))
  | cons z l => exact ⟨z,rfl⟩

theorem chosen_least (h : least price pool = some y) :
    y ∈ pool ∧ ∀ z ∈ pool, price y ≤ price z := by
  have q (z) : z ∈ Selective.order price pool.toList ↔ z ∈ pool :=
    List.mem_mergeSort.trans mem_toList
  have p := Selective.sorted price pool.toList
  rw [least] at h
  cases e : Selective.order price pool.toList with
  | nil => simp [e] at h
  | cons z l =>
    rw [e] at p h
    obtain rfl := Option.some.inj h
    refine ⟨(q _).mp (by rw [e]; exact List.mem_cons_self),fun w m => ?_⟩
    have r := (q w).mpr m
    rw [e] at r
    rcases List.mem_cons.mp r with rfl|a
    · exact le_rfl
    exact (List.pairwise_cons.mp p).1 w a

def bucket (key : α → β) (pool : Finset α) (y : α) := pool.filter fun z => key z = key y

def keep (price : α → ℚ) (key : α → β) (pool : Finset α) :=
  pool.filter fun y => least price (bucket key pool y) = some y

theorem in_pool (h : y ∈ keep price key pool) : y ∈ pool := (mem_filter.mp h).1

theorem unique_key (h : y ∈ keep price key pool) (r : t ∈ keep price key pool)
    (e : key y = key t) : y = t := by
  have a := (mem_filter.mp h).2
  have b := (mem_filter.mp r).2
  simp only [bucket,e] at a b
  exact Option.some.inj (a.symm.trans b)

theorem saved (price : α → ℚ) (key : α → β) (h : y ∈ pool) :
    ∃ z ∈ keep price key pool, key z = key y ∧ price z ≤ price y := by
  have a : y ∈ bucket key pool y := mem_filter.mpr ⟨h,rfl⟩
  obtain ⟨z,t⟩ := some_least price a
  obtain ⟨m,r⟩ := chosen_least t
  obtain ⟨p,e⟩ := mem_filter.mp m
  exact ⟨z,mem_filter.mpr ⟨p,by simpa only [bucket,e] using t⟩,e,r y a⟩

end
end Erdos1189.Flags
