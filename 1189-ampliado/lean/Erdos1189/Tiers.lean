import Erdos1189.FibreRatio
/-! Four thresholds for the lengths of representatives. The light endpoints
of two-coordinate rows are treated separately. -/
namespace Erdos1189.Incidence
open Finset
open scoped Classical
noncomputable section
variable {I J : Type} {S : I → Finset J} {D : J → Finset ℕ}
    {U T W : Finset J} {A B R : Finset I} {j : J} {s : ℕ}
variable {d b h c k : ℕ} {a : I → J → ℕ} {i : I} {x : J → ℕ}

def pairs (S : I → Finset J) (A : Finset I) (j : J) :=
  (uses S A j).filter fun i => (S i).card = 2

def heavy (S : I → Finset J) (A : Finset I) (h : ℕ) (j : J) :=
  h < (pairs S A j).card

def lightPair (S : I → Finset J) (A : Finset I) (h : ℕ) (i : I) :=
  (S i).card = 2 ∧ ∀ j ∈ S i, ¬ heavy S A h j

def tier (S : I → Finset J) (A : Finset I) (h d : ℕ) (i : I) :=
  if (S i).card ≤ 1 then 0
  else if (S i).card = 2 then (if lightPair S A h i then 2 else 1)
  else if (S i).card ≤ d then 3 else 4

def rate (z m : ℕ) : ℝ := ((4:ℝ)/(3*z))^m

def Scales (k d s b c h : ℕ) :=
  2 ≤ d ∧ 2 ≤ s ∧ s ≤ b ∧ b ≤ c ∧
  k * rate 2 d ≤ (1:ℝ)/16 ∧ k * rate s 3 ≤ (1:ℝ)/16 ∧
  h * rate b 2 ≤ (1:ℝ)/16 ∧ k * rate c 2 ≤ (1:ℝ)/16

def target (s b c r : ℕ) := if r = 0 then c else if r = 1 then b else if r = 2 then s else 2

def permitted (S : I → Finset J) (A : Finset I) (h : ℕ) (j : J) (r : ℕ) :=
  r ≤ 3 ∧ (r = 1 → ¬ heavy S A h j)

theorem risk_rate (l : 2 ≤ b) (g : ∀ j ∈ T, b ≤ (D j).card) (m : k ≤ T.card) :
    risk D T ≤ rate b k := by
  have v : (0:ℝ) < b := Nat.cast_pos.mpr (by omega)
  have f : (b:ℝ)^T.card ≤ ∏ t ∈ T, ((D t).card : ℝ) := by
    rw [←prod_const]
    exact_mod_cast (show ∏ _j ∈ T, b ≤ ∏ t ∈ T, (D t).card from prod_le_prod g)
  have e : (4/3:ℝ)/(b:ℝ) = 4/(3*b:ℝ) := by ring
  have r : 4/(3*b:ℝ) ≤ 1 := by
    have u : (2:ℝ) ≤ b := by exact_mod_cast l
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold risk rate
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) f).trans
  rw [←div_pow,e]
  exact pow_le_pow_of_le_one (by positivity) r m

def failList (D : J → Finset ℕ) (S : I → Finset J) (A : Finset I)
    (a : I → J → ℕ) (h d : ℕ) (j : J) (r : ℕ) :=
  (D j).filter fun t => ∀ i ∈ A, j ∈ S i → a i j = t → r < tier S A h d i

def usable (D : J → Finset ℕ) (S : I → Finset J) (A : Finset I)
    (a : I → J → ℕ) (d s b c h : ℕ) (j : J) :=
  ∀ r, permitted S A h j r → (failList D S A a h d j r).card < target s b c r

def listChoice (U : Finset J) (D : J → Finset ℕ) (S : I → Finset J) (A : Finset I)
    (a : I → J → ℕ) (d s b c h : ℕ) (F : J → Finset ℕ) :=
  ∀ j ∈ U, ∃ r, permitted S A h j r ∧ target s b c r ≤ (F j).card ∧
    F j ⊆ failList D S A a h d j r

def feasibleRows (F : J → Finset ℕ) (S : I → Finset J) (A : Finset I) (a : I → J → ℕ) :=
  A.filter fun i => ∀ j ∈ S i, a i j ∈ F j

variable {F : J → Finset ℕ}

theorem enough_letters (l : listChoice U D S A a d s b c h F)
    (p : Scales k d s b c h) (m : j ∈ U) :
    2 ≤ (F j).card := by
  obtain ⟨r,_,y,_⟩ := l j m
  have g := p.2.1
  have v := p.2.2.1
  have w := p.2.2.2.1
  unfold target at y
  split_ifs at y <;> omega


theorem scale_minima (p : Scales k d s b c h) {r u : ℕ} (e : r < u) (l : u ≤ 3) :
    s ≤ target s b c r ∧ (u ≤ 2 → b ≤ target s b c r) ∧ (u ≤ 1 → c ≤ target s b c r) := by
  have v := p.2.2.1
  have w := p.2.2.2.1
  unfold target
  split_ifs <;> omega

theorem rate_nn (z m : ℕ) : 0 ≤ rate z m := by
  unfold rate
  positivity

theorem row_risk (l : listChoice U D S A a d s b c h F)
    (p : Scales k d s b c h) (g : ∀ i ∈ A, (S i).Nonempty ∧ S i ⊆ U)
    (m : i ∈ feasibleRows F S A a) :
    risk F (S i) ≤ rate 2 d + rate s 3 + rate c 2 +
      (if lightPair S A h i then rate b 2 else 0) := by
  obtain ⟨b₀,f⟩ := mem_filter.mp m
  have y (t : J) (e : t ∈ S i) :
      ∃ r, r < tier S A h d i ∧ target s b c r ≤ (F t).card := by
    obtain ⟨r,_,y,q⟩ := l t ((g _ b₀).2 e)
    exact ⟨r,(mem_filter.mp (q (f t e))).2 _ b₀ e rfl,y⟩
  have v := p.2.1
  have o := p.2.2.1
  have w := p.2.2.2.1
  have n₀ := rate_nn 2 d
  have n₁ := rate_nn s 3
  have n₂ := rate_nn c 2
  have n₃ := rate_nn b 2
  have n₄ : 0 ≤ (if lightPair S A h i then rate b 2 else 0) := by split <;> linarith
  by_cases u : (S i).card ≤ 1
  · obtain ⟨t,z⟩ := (g i b₀).1
    obtain ⟨r,q,_⟩ := y _ z
    simp [tier,u] at q
  by_cases q : (S i).card = 2
  · by_cases z : lightPair S A h i
    · have h' : ∀ t ∈ S i, b ≤ (F t).card := by
        intro t e
        obtain ⟨r,q',d'⟩ := y _ e
        have x : r < 2 := by simpa [tier,u,q,z] using q'
        exact ((scale_minima p x (by decide)).2.1 le_rfl).trans d'
      rw [ite_eq_left z]
      exact (risk_rate (by omega) h' q.ge).trans (by linarith)
    · have h' : ∀ t ∈ S i, c ≤ (F t).card := by
        intro t e
        obtain ⟨r,q',d'⟩ := y _ e
        have x : r < 1 := by simpa [tier,u,q,z] using q'
        exact ((scale_minima p x (by decide)).2.2 le_rfl).trans d'
      exact (risk_rate (by omega) h' q.ge).trans (by linarith)
  · by_cases z : (S i).card ≤ d
    · have h' : ∀ t ∈ S i, s ≤ (F t).card := by
        intro t e
        obtain ⟨r,q',d'⟩ := y _ e
        have x : r < 3 := by simpa [tier,u,q,z] using q'
        exact (scale_minima p x le_rfl).1.trans d'
      exact (risk_rate v h' (show 3 ≤ (S i).card by omega)).trans (by linarith)
    · have l' : ∀ t ∈ S i, 2 ≤ (F t).card := fun t e => enough_letters l p ((g _ b₀).2 e)
      exact (risk_rate le_rfl l' (le_of_not_ge z)).trans (by linarith)

end
end Erdos1189.Incidence
