import Erdos1189.TapeNeighbors
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}

/-! Interleaved mixed-radix digits. Every residue of the period occurs. -/

def unitAt (u : List ℕ) (i : ℕ) := (u.takeWhile (fun j => decide (j ≠ i))).prod

def serial (u : List ℕ) (z : Index) := ∑ i ∈ u.toFinset, z i * unitAt u i

theorem serial_cons (f : i ∉ u) (z : Index) :
    serial (i::u) z = z i + i * serial u z := by
  rw [serial,List.toFinset_cons,sum_insert (by simpa using f)]
  have l : unitAt (i::u) i = 1 := by simp [unitAt]
  rw [l,mul_one,serial,mul_sum]
  congr 1
  refine sum_congr rfl fun j m => ?_
  have t : i ≠ j := fun y => f (by simpa [y] using m)
  simp [unitAt,t,mul_left_comm]

theorem serial_join (f : i ∉ u) (s : z.support ⊆ u.toFinset) (n : ℕ) :
    serial (i::u) (join i (n,z)) = n + i * serial u z := by
  rw [serial_cons f,joined (off s f)]
  congr 2
  exact sum_congr rfl fun j m => by rw [joined_off (show i ≠ j from fun y =>
    f (by simpa [y] using m))]

theorem serial_onto (d : u.Nodup) (v : ∀ i ∈ u, 1 < i) (h : n < u.prod) :
    ∃ z ∈ opts digit u, serial u z = n := by
  induction u generalizing n with
  | nil =>
    have : n = 0 := by simp at h; exact h
    exact ⟨0,by simp [opts],by simp [serial,this]⟩
  | cons i u ih =>
    obtain ⟨f,t⟩ := List.nodup_cons.mp d
    have y : 0 < i := Nat.zero_lt_of_lt (v i List.mem_cons_self)
    have l : n / i < u.prod := (Nat.div_lt_iff_lt_mul y).mpr (by
      rwa [mul_comm,←List.prod_cons])
    obtain ⟨z,m,e⟩ := ih t (fun j w => v j (List.mem_cons_of_mem _ w)) l
    refine ⟨join i (n%i,z),?_,?_⟩
    · rw [opts]
      exact mem_image.mpr ⟨(n%i,z),mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ y),m⟩,rfl⟩
    rw [serial_join f ((opts_iff t).mp m).1,e,Nat.mod_add_div]

theorem prod_positive (v : ∀ i ∈ u, 1 < i) : 0 < u.prod := by
  induction u with
  | nil => simp
  | cons i u ih =>
    exact mul_pos (Nat.zero_lt_of_lt (v i List.mem_cons_self))
      (ih (fun j m => v j (List.mem_cons_of_mem _ m)))

end
end Erdos1189.Tape
