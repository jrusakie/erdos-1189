import Erdos1189.SignalArrows
namespace Erdos1189.Orbit
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v w : List ℕ} {S T U D A : Mask}
    {b c e : Index} {ξ : ℂ} {a z : ℕ → ℕ}
open Tape Erdos1189.Indicator Erdos1189.Register
variable {X Y V R : Device}

/-! Coordinatewise cyclic arithmetic on the short exponent alphabet.
Subtraction is used only in the convolution transition. -/

def plusAt (i e b : ℕ) := (e+b)%i
def minusAt (i e b : ℕ) := (e+(i-b))%i

def add (u : List ℕ) (e b : Index) := localize u (fun i => plusAt i (e i) (b i))
def sub (u : List ℕ) (e b : Index) := localize u (fun i => minusAt i (e i) (b i))

theorem add_at (m : i ∈ u) (e b : Index) : add u e b i = plusAt i (e i) (b i) :=
  localize_at (fun j => plusAt j (e j) (b j)) m

theorem sub_at (m : i ∈ u) (e b : Index) : sub u e b i = minusAt i (e i) (b i) :=
  localize_at (fun j => minusAt j (e j) (b j)) m

def legal (u : List ℕ) := ∀ i ∈ u.toFinset, 1 < i

theorem size (v : legal u) (m : i ∈ u) : 0 < i :=
  Nat.zero_lt_one.trans (v i (List.mem_toFinset.mpr m))

theorem zero_mem (d : u.Nodup) (v : legal u) : (0 : Index) ∈ opts digit u :=
  at_zero u d (fun i m => v i (List.mem_toFinset.mpr m))

theorem add_mem (d : u.Nodup) (v : legal u) (e b : Index) : add u e b ∈ opts digit u :=
  localize_mem d (fun _ m => mem_range.mpr (Nat.mod_lt _ (size v m)))

theorem sub_mem (d : u.Nodup) (v : legal u) (e b : Index) : sub u e b ∈ opts digit u :=
  localize_mem d (fun _ m => mem_range.mpr (Nat.mod_lt _ (size v m)))

theorem site_lt (d : u.Nodup) (h : e ∈ opts digit u) (m : i ∈ u) : e i < i :=
  mem_range.mp (((opts_iff d).mp h).2 i m)

theorem plus_minus (d : u.Nodup) (v : legal u) (m : b ∈ opts digit u)
    (n : e ∈ opts digit u) : sub u (add u e b) b = e := by
  apply ext_index ((opts_iff d).mp (sub_mem d v _ _)).1 ((opts_iff d).mp n).1
  intro i t
  rw [sub_at t,add_at t,minusAt,plusAt,Nat.mod_add_mod,add_assoc,
    Nat.add_sub_of_le (site_lt d m t).le,Nat.add_mod_right,Nat.mod_eq_of_lt (site_lt d n t)]

theorem minus_plus (d : u.Nodup) (v : legal u) (m : b ∈ opts digit u)
    (n : e ∈ opts digit u) : add u (sub u e b) b = e := by
  apply ext_index ((opts_iff d).mp (add_mem d v _ _)).1 ((opts_iff d).mp n).1
  intro i t
  rw [add_at t,sub_at t,plusAt,minusAt,Nat.mod_add_mod,add_assoc,
    Nat.sub_add_cancel (site_lt d m t).le,Nat.add_mod_right,Nat.mod_eq_of_lt (site_lt d n t)]

theorem turn_sum {K : Type} [AddCommMonoid K] (d : u.Nodup) (v : legal u)
    (m : b ∈ opts digit u) (f : Index → K) :
    ∑ e ∈ opts digit u, f (add u e b) = ∑ e ∈ opts digit u, f e := by
  apply sum_bij' (fun e _ => add u e b) (fun e _ => sub u e b)
  · exact fun _ _ => add_mem d v _ _
  · exact fun _ _ => sub_mem d v _ _
  · exact fun _ n => plus_minus d v m n
  · exact fun _ n => minus_plus d v m n
  exact fun _ _ => rfl

end
end Erdos1189.Orbit
