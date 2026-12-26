import Erdos1189.TapeDigits
import Erdos1189.Sieve
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}

/-! Simultaneous test for a legal decoration. A nonzero value constant
in the digits supplies a covering with its selected labels. -/

def struck (u : List ℕ) (c z : Index) :=
  c.support.filter (fun i => serial u z ≡ c i - 1 [MOD i])

def hits (k : ℕ) (u : List ℕ) (c z : Index) : FieldAt k := (struck u c z).card

theorem hits_ne (t : c.support.card ≤ k) :
    hits k u c z ≠ 0 ↔ ∃ i ∈ c.support, serial u z ≡ c i - 1 [MOD i] := by
  have v : (struck u c z).card < characteristic k :=
    ((card_le_card (filter_subset _ _)).trans t).trans_lt (sizes k).2.1
  rw [hits,Ne,ZMod.natCast_eq_zero_iff]
  have h : characteristic k ∣ (struck u c z).card ↔ (struck u c z).card = 0 :=
    ⟨fun d => Nat.eq_zero_of_dvd_of_lt d v,fun e => by rw [e]; exact dvd_zero _⟩
  rw [h,←Ne,←Nat.pos_iff_ne_zero,card_pos]
  simp [Finset.Nonempty,struck]

theorem hits_cover (d : u.Nodup) (v : ∀ i ∈ u, 1 < i)
    (w : c ∈ opts token u) (t : c.support.card ≤ k)
    (h : ∀ z ∈ opts digit u, hits k u c z ≠ 0) : IsCoveringSet c.support := by
  have e := (tokens d).mp w
  have j := prod_positive v
  refine ⟨fun i m => v i (List.mem_toFinset.mp (e.1 m)),fun i => ((c i - 1 : ℕ) : ℤ),?_⟩
  intro y
  obtain ⟨z,m,l⟩ := serial_onto d v (rep y j).isLt
  obtain ⟨i,f,q⟩ := (hits_ne t).mp (h z m)
  have g : i ∣ u.prod := List.dvd_prod (List.mem_toFinset.mp (e.1 f))
  rw [l] at q
  exact ⟨i,f,((rep_modEq y j).symm.of_dvd (Int.natCast_dvd_natCast.mpr g)).trans
    (Int.natCast_modEq_iff.mpr q)⟩

theorem markable (d : u.Nodup) (s : S ⊆ u.toFinset) (t : S.card ≤ k)
    (h : IsCoveringSet S) :
    ∃ c ∈ opts token u, c.support = S ∧ ∀ z, hits k u c z ≠ 0 := by
  obtain ⟨v,a,b⟩ := h
  let m (i : ℕ) : ℕ := if f : i ∈ S then
    (rep (a i) (Nat.zero_lt_of_lt (v i f))).val + 1 else 0
  let c : Index := ⟨S,m,by
    intro i
    by_cases q : i ∈ S <;> simp [m,q]⟩
  refine ⟨c,(tokens d).mpr ⟨s,?_⟩,rfl,?_⟩
  · intro i _
    change m i ≤ i
    by_cases q : i ∈ S
    · unfold m
      rw [dite_eq_left q]
      exact (rep (a i) (Nat.zero_lt_of_lt (v i q))).isLt
    simp [m,q]
  intro z
  obtain ⟨i,f,b'⟩ := b (serial u z)
  refine (hits_ne (c:=c) t).mpr ⟨i,f,?_⟩
  change serial u z ≡ m i - 1 [MOD i]
  simp only [m,dite_eq_left f,Nat.add_sub_cancel]
  exact Int.natCast_modEq_iff.mp
    (b'.trans (rep_modEq _ (Nat.zero_lt_of_lt (v i f))).symm)

end
end Erdos1189.Tape
