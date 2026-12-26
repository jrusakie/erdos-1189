import Erdos1189.PriceTriangle
/-! Six packets in the group of order 12. All reductions below are in the kernel. -/
namespace Erdos1189.Pattern
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {u v : List ℕ} {S T U D : Finset ℕ}
    {L k m i j n r d : ℕ} {b c : Index} {a g : ℕ → ℕ} {f p : Index → ℚ}

def tails (x y z : ℕ) : Finset ℕ := {x,y,z,x+y,x+z,y+z,x+y+z}

def avoid (a b c t : ℕ) : Prop :=
  ¬12 ∣ t ∧ ¬12 ∣ t+a ∧ ¬12 ∣ t+b ∧ ¬12 ∣ t+c ∧ ¬12 ∣ t+a+b ∧
  ¬12 ∣ t+a+c ∧ ¬12 ∣ t+b+c ∧ ¬12 ∣ t+a+b+c

def room (a b c : ℕ) : Finset ℕ := (range 12).filter fun t =>
  decide (¬12 ∣ t ∧ ¬12 ∣ t+a ∧ ¬12 ∣ t+b ∧ ¬12 ∣ t+c ∧ ¬12 ∣ t+a+b ∧
    ¬12 ∣ t+a+c ∧ ¬12 ∣ t+b+c ∧ ¬12 ∣ t+a+b+c)

theorem no_room :
    ∀ a ∈ ({4,8} : Finset ℕ), ∀ b ∈ ({3,6,9} : Finset ℕ), ∀ c ∈ ({2,4,6,8,10} : Finset ℕ),
      ¬12 ∣ a+b → ¬12 ∣ a+c → ¬12 ∣ b+c → ¬12 ∣ a+b+c →
      ∀ x ∈ room a b c, ∀ y ∈ room a b c, (x+y)%12 ∈ room a b c →
      ∀ z ∈ room a b c, (x+z)%12 ∈ room a b c → (y+z)%12 ∈ room a b c →
        (x+y+z)%12 ∉ room a b c := by decide

theorem room_of (a b c t A B C T : ℕ)
    (p : a ≡ A [MOD 12]) (q : b ≡ B [MOD 12]) (r : c ≡ C [MOD 12])
    (u : t ≡ T [MOD 12]) (l : t < 12)
    (h : avoid A B C T) : t ∈ room a b c := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  refine mem_filter.mpr ⟨mem_range.mpr l,decide_eq_true ?_⟩
  exact ⟨mt (u.dvd_iff dvd_rfl).mp h0,mt ((u.add p).dvd_iff dvd_rfl).mp h1,
    mt ((u.add q).dvd_iff dvd_rfl).mp h2,mt ((u.add r).dvd_iff dvd_rfl).mp h3,
    mt (((u.add p).add q).dvd_iff dvd_rfl).mp h4,mt (((u.add p).add r).dvd_iff dvd_rfl).mp h5,
    mt (((u.add q).add r).dvd_iff dvd_rfl).mp h6,
    mt ((((u.add p).add q).add r).dvd_iff dvd_rfl).mp h7⟩

theorem mod_twelve (a : ℕ) : a%12 ≡ a [MOD 12] := Nat.mod_mod _ _

theorem packed {a b c x y z : ℕ}
    (m : 4 ∣ a) (n : 3 ∣ b) (p : 2 ∣ c)
    (f : ∀ i ∈ tails a b c, ¬12 ∣ i)
    (g : ∀ i ∈ tails x y z, avoid a b c i) : False := by
  have E (a b c : ℕ) (f : ∀ i ∈ tails a b c, ¬12 ∣ i) :
      ¬12 ∣ a ∧ ¬12 ∣ b ∧ ¬12 ∣ c ∧ ¬12 ∣ a+b ∧ ¬12 ∣ a+c ∧ ¬12 ∣ b+c ∧ ¬12 ∣ a+b+c :=
    ⟨f _ (by simp [tails]),f _ (by simp [tails]),f _ (by simp [tails]),
      f _ (by simp [tails]),f _ (by simp [tails]),f _ (by simp [tails]),f _ (by simp [tails])⟩
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := E _ _ _ f
  have A : a%12 ∈ ({4,8} : Finset ℕ) := by simp; omega
  have B : b%12 ∈ ({3,6,9} : Finset ℕ) := by simp; omega
  have C : c%12 ∈ ({2,4,6,8,10} : Finset ℕ) := by simp; omega
  have d := mod_twelve a
  have e := mod_twelve b
  have w := mod_twelve c
  have G {j i : ℕ} (u : j ≡ i [MOD 12]) (v : i ∈ tails x y z) :
      j%12 ∈ room (a%12) (b%12) (c%12) :=
    room_of _ _ _ _ _ _ _ _ d e w ((mod_twelve j).trans u) (by omega) (g i v)
  have H (j : ℕ) (v : j ∈ tails x y z) := G (Nat.ModEq.refl j) v
  have X := mod_twelve x
  have Y := mod_twelve y
  have Z := mod_twelve z
  exact no_room _ A _ B _ C (mt ((d.add e).dvd_iff dvd_rfl).mp h4)
    (mt ((d.add w).dvd_iff dvd_rfl).mp h5) (mt ((e.add w).dvd_iff dvd_rfl).mp h6)
    (mt (((d.add e).add w).dvd_iff dvd_rfl).mp h7)
    _ (H x (by simp [tails])) _ (H y (by simp [tails])) (G (X.add Y) (by simp [tails]))
    _ (H z (by simp [tails])) (G (X.add Z) (by simp [tails])) (G (Y.add Z) (by simp [tails]))
    (G ((X.add Y).add Z) (by simp [tails]))
end
end Erdos1189.Pattern
