import Erdos1189.CyclicRead
/-! Average only over the prime-to-characteristic part. Keep the
constant coordinate in the group algebra of the remaining power. -/
namespace Erdos1189.Camino
noncomputable section
open Finset Erdos1189.Span Erdos1189.Phase
open scoped Classical
variable {K Z : Type} [Field K] {L k m j n s i r z p q : ℕ} {a f : ℕ → ℕ} {U X Y : Finset ℕ}
    {u : List ℕ} {b c : Index} {ξ : K} {C : Col}

def mono (f : ℕ → K) (b : Index) := b.prod (fun i n => f i ^ n)

theorem mono_zero (f : ℕ → K) : mono f 0 = 1 := by simp [mono]

theorem mono_step (f : ℕ → K) : mono f (step i 1) = f i := by
  simp [mono,step,Finsupp.prod_single_index]

theorem mono_add (f : ℕ → K) (b c : Index) : mono f (b+c) = mono f b * mono f c :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

def token (L m : ℕ) (f : ℕ → K) (ξ : K) (z : ℕ) (b : Index) : Shift K m :=
  ((ξ ^ load L b) ^ z * mono f b) • (stepOne K m ^ load L b)

theorem token_add (L m : ℕ) (f : ℕ → K) (ξ : K) (z : ℕ) (b c : Index) :
    token L m f ξ z (b+c) = token L m f ξ z b * token L m f ξ z c := by
  rw [token,token,token,mono_add,load_add,pow_add,mul_pow,pow_add,
    smul_mul_assoc,mul_smul_comm,smul_smul,mul_mul_mul_comm]

def atBalance (f : ℕ → K) (Z : Type) : Chain K Z →ₗ[K] K :=
  Finsupp.linearCombination K (fun t => mono f t.1)

theorem at_cell (f : ℕ → K) : atBalance f Z (cell b []) = mono f b := by
  rw [atBalance,cell,Finsupp.linearCombination_single,one_smul]

theorem sum_cell (h : IsPrimitiveRoot ξ q) (c : q.Coprime m) (f : ℕ → K) (Z : Type) (b : Index) :
    ∑ z ∈ range q, origin K m (liftWord (token (q*m) m f ξ z) Z (cell b [])) =
      (q : K) * atBalance f Z (Phase.project (q*m) (cell b [])) := by
  simp only [lift_cell,token,map_smul,origin_power,smul_eq_mul,←sum_mul,character_sum h,project_cell]
  have v : q*m ∣ load (q*m) b ↔ q ∣ load (q*m) b ∧ m ∣ load (q*m) b :=
    ⟨fun t => ⟨(dvd_mul_right ..).trans t,(dvd_mul_left ..).trans t⟩,
      fun t => c.mul_dvd_of_dvd_of_dvd t.1 t.2⟩
  by_cases e : q ∣ load (q*m) b <;> by_cases y : m ∣ load (q*m) b <;>
    simp [v,e,y,at_cell]

theorem sum_balance (h : IsPrimitiveRoot ξ q) (c : q.Coprime m) (f : ℕ → K) (Z : Type)
    (C : Col) :
    ∑ z ∈ range q, origin K m (liftWord (token (q*m) m f ξ z) Z (parse K Z C)) =
      (q : K) * atBalance f Z (parse K Z (balance (q*m) C)) := by
  rw [read_balance]
  induction C with
  | nil => simp [parse]
  | cons y C ih =>
    rcases y with ⟨b,t⟩
    simp only [parse,map_add,map_smul,sum_add_distrib,smul_eq_mul,←mul_sum,
      sum_cell h c f Z b,ih]
    ring

end
end Erdos1189.Camino
