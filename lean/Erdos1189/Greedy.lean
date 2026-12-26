import Erdos1189.Bottleneck

/-! Delete labels in decreasing order while a full matching remains.
At any threshold, every retained larger label is indispensable even
when all small labels are restored at once. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C D G : Mask} {d r t : ℕ}

def cheapest (G D : Mask) := Scalar.trim (Leads G) (D.sort (· ≥ ·)) D

theorem cheapest_image (h : Leads G D) : ImageOf G D (cheapest G D) := by
  refine Scalar.trim_ok (R:=fun A => A.card = G.card ∧ Leads G A) ?_ h ?_
  · intro X
    exact ⟨fun l => l.image_exists,fun ⟨A,s,_,z⟩ => z.trans (sub_leads s)⟩
  · exact fun _ _ _ a ma n => False.elim (n (by simpa using ma))

theorem trim_ordered (G D : Mask) (l : List ℕ) (desc : l.Pairwise (· ≥ ·)) :
    let A := Scalar.trim (Leads G) l D
    A ⊆ D ∧ ∀ r ∈ A, r ∈ l → ∀ t < r, ¬Leads G (A.erase r ∪ upto D t) := by
  induction l generalizing D with
  | nil => simp [Scalar.trim]
  | cons d l ih =>
    obtain ⟨p,q⟩ := List.pairwise_cons.mp desc
    simp only [Scalar.trim]
    split
    · have h := ih (D.erase d) q
      refine ⟨h.1.trans (erase_subset _ _),?_⟩
      intro r m e t hr z
      have ne := (mem_erase.mp (h.1 m)).1
      have u := (List.mem_cons.mp e).resolve_left ne
      apply h.2 r m u t hr
      have s : upto D t ⊆ upto (D.erase d) t := by
        intro a b
        obtain ⟨aD,at'⟩ := mem_upto.mp b
        exact mem_upto.mpr ⟨mem_erase.mpr ⟨(at'.trans_lt (hr.trans_le (p r u))).ne,aD⟩,at'⟩
      exact z.trans (sub_leads (union_subset_union_right s))
    · rename_i no
      have h := ih D q
      refine ⟨h.1,?_⟩
      intro r m e t hr z
      rcases List.mem_cons.mp e with rfl|u
      · apply no
        have s : upto D t ⊆ D.erase r := by
          intro a b
          obtain ⟨aD,at'⟩ := mem_upto.mp b
          exact mem_erase.mpr ⟨(at'.trans_lt hr).ne,aD⟩
        exact z.trans (sub_leads (union_subset (erase_subset_erase r h.1) s))
      · exact h.2 r m u t hr z

theorem cheapest_stuck (m : r ∈ cheapest G D) (lt : t < r) :
    ¬Leads G (((cheapest G D) ∪ upto D t).erase r) := by
  have h := trim_ordered G D _ (pairwise_sort D (· ≥ ·))
  have p := h.2 r m ((mem_sort _).mpr (h.1 m)) t lt
  intro l
  apply p
  apply l.trans
  apply sub_leads
  intro a ha
  obtain ⟨ne,s⟩ := mem_erase.mp ha
  rcases mem_union.mp s with n|u
  · exact mem_union_left _ (mem_erase.mpr ⟨ne,n⟩)
  · exact mem_union_right _ u

end Erdos1189.Transport
