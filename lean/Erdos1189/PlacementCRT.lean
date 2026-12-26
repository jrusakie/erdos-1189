import Erdos1189.PlacementBridge
/-! Simultaneous residue differences determine one translate. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}

open Grid Phase
variable {L : ℕ} {ξ : K} {f g : Choice}


def Consensus (U : Mask) (f : Choice) :=
  ∀ i ∈ U, ∀ j ∈ U, ∀ d, d ∣ i → d ∣ j → f i ≡ f j [MOD d]

theorem crt (p : 0 < L) (v : ∀ i ∈ U, i ∣ L)
    (w : Consensus U f) : ∃ n < L, ∀ i ∈ U, n ≡ f i [MOD i] := by
  let serv (x : Place L) := ∃ i ∈ U, x ∈ support L i
  have pick (x : Place L) : ∃ i, serv x → i ∈ U ∧ x ∈ support L i := by
    by_cases h : serv x
    · obtain ⟨i,s,e⟩ := h
      exact ⟨i,fun _ => ⟨s,e⟩⟩
    exact ⟨0,fun j => (h j).elim⟩
  choose i m using pick
  obtain ⟨n,h⟩ := (encodeEquiv p.ne').surjective (fun x => encode L (f (i x)) x)
  refine ⟨n.val,n.isLt,fun j z => (modEq_iff_digits p.ne' (v j z) _ _).mpr ?_⟩
  intro x t
  obtain ⟨s,e⟩ := m x ⟨j,z,t⟩
  have b (a : ℕ) (u : a ∈ U) (l : x ∈ support L a) :
      x.fst.val ^ (x.snd.val + 1) ∣ a :=
    ((base_prime x).pow_dvd_iff_le_factorization (ne_zero_of_dvd_ne_zero p.ne' (v a u))).mpr
      (mem_support.mp l)
  have g : encode L n.val x = encode L (f (i x)) x := congrFun h x
  rw [g]
  exact Fin.ext ((prime_digits_iff ..).mp (w _ s _ z _ (b _ s e) (b _ z t)) _ (Nat.lt_succ_self _))

def Deltas (U : Mask) (f g : Choice) :=
  ∀ i ∈ U, ∀ j ∈ U, ∀ d, d ∣ i → d ∣ j → f j + g i ≡ g j + f i [MOD d]

def offset (L : ℕ) (f g : Choice) (i : ℕ) := g i + (L - f i)

theorem agree (p : 0 < L) (v : ∀ i ∈ U, i ∣ L)
    (freg : Regular U f) (w : Deltas U f g) : Consensus U (offset L f g) := by
  intro i l j z d m n
  have s (a : ℕ) (b : a ∈ U) :
      offset L f g a + f a = g a + L := by
    rw [offset,add_assoc,Nat.sub_add_cancel ((freg _ b).le.trans (Nat.le_of_dvd p (v a b)))]
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (f i+f j))
  rw [←add_assoc,s i l,add_comm (f i) (f j),←add_assoc,s j z,
    add_right_comm,add_right_comm (g j),add_comm (g i)]
  exact (w _ l _ z _ m n).add_right _

theorem translate (p : 0 < L) (v : ∀ i ∈ U, i ∣ L)
    (freg : Regular U f) (greg : Regular U g) (zero : ∀ i ∉ U, g i = 0)
    (w : Deltas U f g) : ∃ n ≤ L, g = advance L n U f := by
  obtain ⟨r,t,h⟩ := crt p v (agree p v freg w)
  refine ⟨L-r,Nat.sub_le _ _,?_⟩
  funext i
  by_cases a : i ∈ U
  · rw [advance,ite_eq_left a,Nat.sub_sub_self t.le]
    have s := (h i a).add_left (f i)
    rw [offset,add_left_comm (f i) (g i),Nat.add_sub_of_le
      ((freg _ a).le.trans (Nat.le_of_dvd p (v i a)))] at s
    exact (show (f i+r)%i = g i from Eq.trans s
      (by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (v i a),add_zero,Nat.mod_mod,
        Nat.mod_eq_of_lt (greg _ a)])).symm
  rw [advance,ite_eq_right a,zero i a]

end
end Erdos1189.Fibre
