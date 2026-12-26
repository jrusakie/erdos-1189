import Erdos1189.DaVol
import Erdos1189.DlClock
import Mathlib.Algebra.BigOperators.Associated

namespace Erdos1189.Dense
open Finset Filter Dc
open scoped Classical
noncomputable section

variable {S T M : Scope} {n a b p : ℕ}

theorem prime_in_volume (pr : ∀ q ∈ S, Nat.Prime q) (hp : p.Prime) :
    p ∣ volume S ↔ p ∈ S := by
  rw [volume,hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,e⟩
    rwa [(Nat.prime_dvd_prime_iff_eq hp (pr q hq)).mp e]
  · intro h
    exact ⟨_,h,dvd_rfl⟩

theorem upper_volume (h : Upper n M S) : 0 < volume S := by
  exact prod_pos fun p hp => (h.2 _ hp).1.pos

theorem read_scope (h : Upper n M S) (h' : Upper n M T)
    (e : volume S * a = volume T * b) (hb : b ∣ lowN n M) : S ⊆ T := by
  intro p hp
  have pr := (h.2 _ hp).1
  have d : p ∣ volume T*b := e ▸ dvd_mul_of_dvd_left (dvd_prod_of_mem id hp) a
  exact (prime_in_volume (fun q hq => (h'.2 q hq).1) pr).mp
    ((pr.dvd_mul.mp d).resolve_right (fun k => upper_free h hp (k.trans hb)))

theorem eq_scope (h : Upper n M S) (h' : Upper n M T)
    (e : volume S * a = volume T * b) (ha : a ∣ lowN n M) (hb : b ∣ lowN n M) : S = T :=
  Subset.antisymm (read_scope h h' e hb) (read_scope h' h e.symm ha)

theorem volume_dvd_card (hp : p ∈ S) : p ∣ volume S := dvd_prod_of_mem id hp

def face (n l : ℕ) (f : ℕ → Scope) (a : ℕ) : Scope :=
  if h : dlGood n l f a then h.choose_spec.choose else ∅

variable {l : ℕ} {f : ℕ → Scope}

theorem face_spec (ha : dlGood n l f a) :
    Upper n (markers l f) (face n l f a) ∧ Reads l f (face n l f a) ∧
    ∃ b, b ∣ lowN n (markers l f) ∧ a = b * volume (face n l f a) := by
  rw [face,dite_eq_left ha]
  obtain ⟨e,h,r,z⟩ := ha.choose_spec.choose_spec
  exact ⟨h,r,_,e,z⟩

theorem face_dvd (ha : dlGood n l f a) (hp : p ∈ face n l f a) : p ∣ a := by
  obtain ⟨_,_,b,_,e⟩ := face_spec ha
  exact e.symm ▸ dvd_mul_of_dvd_right (volume_dvd_card hp) b

theorem prefix_order {D : ℕ} {V : Pattern} {F : ℕ → Scope} {v w : Scope}
    (h : Layer n D V F) (hv : v ∈ V) (hw : w ∈ V)
    (hs : S ∈ prefixes F v) (ht : T ∈ prefixes F w) (r : rank v ≤ rank w)
    (e : volume S * a = volume T * b) (l : 0 < a) (le : a ≤ room n D S) :
    v = w ∧ S = T ∧ a = b := by
  have sm := (h.room_bounds hv hs).2.2.2
  have sub : T ⊆ S := by
    intro p hp
    obtain ⟨i,hi,fi⟩ := mem_biUnion.mp (prefix_sub ht hp)
    obtain ⟨⟨lp,_⟩,pr⟩ := h.part fi
    have d : p ∣ volume S * a := by rw [e]; exact dvd_mul_of_dvd_left (volume_dvd_card hp) _
    have lt : a < p := calc
      _ ≤ n*a := Nat.le_mul_of_pos_left _ h.pos
      _ ≤ n * room n D S := Nat.mul_le_mul_left n le
      _ ≤ n ^ rank v := sm
      _ ≤ n ^ i := Nat.pow_le_pow_right h.pos (r.trans (h.good.rank_le hw hi))
      _ < p := lp
    exact (prime_in_volume (fun q hq => by
      obtain ⟨j,_,fj⟩ := mem_biUnion.mp (prefix_sub hs hq)
      exact (h.part fj).2) pr).mp
      ((pr.dvd_mul.mp d).resolve_right (fun k => lt.not_ge (Nat.le_of_dvd l k)))
  obtain ⟨rfl,rfl⟩ := h.anti hv hw hs ht sub
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left (h.vol_pos hs) e⟩

theorem prefix_identify {D : ℕ} {V : Pattern} {F : ℕ → Scope} {v w : Scope}
    (h : Layer n D V F) (hv : v ∈ V) (hw : w ∈ V)
    (hs : S ∈ prefixes F v) (ht : T ∈ prefixes F w)
    (e : volume S * a = volume T * b) (l : 0 < a) (le : a ≤ room n D S)
    (l' : 0 < b) (le' : b ≤ room n D T) :
    v = w ∧ S = T ∧ a = b := by
  rcases le_total (rank v) (rank w) with r|r
  · exact prefix_order h hv hw hs ht r e l le
  · obtain ⟨rfl,rfl,rfl⟩ := prefix_order h hw hv ht hs r e.symm l' le'
    exact ⟨rfl,rfl,rfl⟩

end
end Erdos1189.Dense
