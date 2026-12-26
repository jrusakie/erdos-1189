import Erdos1189.Quotas
import Mathlib.Data.Finset.Sort

/-! A one-sided quota problem. The state is just a vector of remaining
demands. Equal suffix problems can be shared. No set chosen so far is
needed. The sentinel L exceeds every budget used by the caller. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C D U S T V W : Mask} {d k x L : ℕ} {R Q : Needs}

theorem meets.mono (h : meets R A) (s : A ⊆ B) : meets R B :=
  fun q m => (h q m).trans (card_le_card (inter_subset_inter s Subset.rfl))

def area (Q : Needs) : Mask := Q.biUnion Prod.fst

theorem meets.trim (h : meets Q A) : meets Q (A ∩ area Q) := by
  intro q m
  refine (h q m).trans (card_le_card ?_)
  intro d v
  obtain ⟨a,b⟩ := mem_inter.mp v
  exact mem_inter.mpr ⟨mem_inter.mpr ⟨a,mem_biUnion.mpr ⟨q,m,b⟩⟩,b⟩

def pay (S : Mask) (Q : Needs) : Needs :=
  Q.image fun q => (q.1,q.2 - (S ∩ q.1).card)

theorem pay_iff (d : Disjoint S T) : meets (pay S Q) T ↔ meets Q (S ∪ T) := by
  have step (q : Need) : live (q.1,q.2 - (S ∩ q.1).card) T ↔ live q (S ∪ T) := by
    change q.2 - (S ∩ q.1).card ≤ (T ∩ q.1).card ↔ q.2 ≤ ((S ∪ T) ∩ q.1).card
    rw [union_inter_distrib_right,card_union_of_disjoint
      (d.mono (inter_subset_left) (inter_subset_left))]
    omega
  constructor
  · intro h q m
    exact (step q).mp (h _ (mem_image_of_mem _ m))
  · intro h q m
    obtain ⟨r,mr,rfl⟩ := mem_image.mp m
    exact (step r).mpr (h r mr)

def charge (L : ℕ) : List ℕ → Needs → ℕ
  | [],Q => if meets Q ∅ then 0 else L
  | d :: ds,Q => min (charge L ds Q) (charge L ds (pay {d} Q)+1)

theorem charge_iff {l : List ℕ} (u : k < L) (nd : l.Nodup) :
    charge L l Q ≤ k ↔ ∃ T ⊆ l.toFinset, T.card ≤ k ∧ meets Q T := by
  induction l generalizing k Q with
  | nil => by_cases h : meets Q ∅ <;> simp [charge,h,u.not_ge]
  | cons d l ih =>
    obtain ⟨n,dn⟩ := List.nodup_cons.mp nd
    rw [charge,min_le_iff,ih u dn,List.toFinset_cons]
    constructor
    · rintro (⟨A,a,t,h⟩|v)
      · exact ⟨A,a.trans (subset_insert _ _),t,h⟩
      obtain ⟨A,a,t,h⟩ := (ih (k:=k-1) (Q:=pay {d} Q) (by omega) dn).mp (by omega)
      have dd : d ∉ A := fun m => n (List.mem_toFinset.mp (a m))
      refine ⟨insert d A,insert_subset_insert d a,?_,?_⟩
      · rw [card_insert_of_notMem dd]; omega
      · simpa only [singleton_union] using (pay_iff (disjoint_singleton_left.mpr dd)).mp h
    · rintro ⟨A,a,t,h⟩
      by_cases m : d ∈ A
      · have al : A.erase d ⊆ l.toFinset := by
          intro b mb
          obtain ⟨ne,w⟩ := mem_erase.mp mb
          exact (mem_insert.mp (a w)).resolve_left ne
        have hit : meets (pay {d} Q) (A.erase d) := by
          apply (pay_iff (disjoint_singleton_left.mpr (notMem_erase _ _))).mpr
          rwa [singleton_union,insert_erase m]
        have e := card_erase_add_one m
        have b := (ih (k:=k-1) (Q:=pay {d} Q) (by omega) dn).mpr ⟨_,al,by omega,hit⟩
        exact Or.inr (by omega)
      · exact Or.inl ⟨A,fun _ e => (mem_insert.mp (a e)).resolve_left
          (by rintro rfl; contradiction),t,h⟩

def price (L : ℕ) (Q : Needs) (S V : Mask) :=
  S.card + charge L (V.sort (· ≤ ·)) (pay S Q)

theorem price_iff (u : k < L) (s : Disjoint S V) :
    price L Q S V ≤ k ↔
      ∃ T ⊆ V, (S ∪ T).card ≤ k ∧ meets Q (S ∪ T) := by
  have eq := charge_iff (k:=k-S.card) (Q:=pay S Q) (L:=L) (by omega)
    (sort_nodup V (· ≤ ·))
  rw [sort_toFinset] at eq
  unfold price
  constructor
  · intro l
    obtain ⟨T,t,h,m⟩ := eq.mp (by omega)
    have dis := s.mono_right t
    refine ⟨T,t,?_,(pay_iff dis).mp m⟩
    rw [card_union_of_disjoint dis]
    omega
  · rintro ⟨T,t,h,m⟩
    have dis := s.mono_right t
    rw [card_union_of_disjoint dis] at h
    have c := eq.mpr ⟨T,t,by omega,(pay_iff dis).mpr m⟩
    omega

end Erdos1189.Transport
