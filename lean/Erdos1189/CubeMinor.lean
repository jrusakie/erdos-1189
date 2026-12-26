import Erdos1189.CubeEntries
/-! Pool deletion and budget reduction only delete rows. -/
namespace Erdos1189.Phase
open Finset Erdos1189.Span
variable {K : Type} [Field K] {Z : Type} {ξ : K} {u v : List ℕ} {S T U : Finset ℕ}
    {L k m i j n r d z : ℕ} {b c : Index} {l : List Z} {x y w : Chain K Z}

def clip (S : Finset ℕ) (j : ℕ) (P : Col) := P.filter fun a =>
  decide (a.1.support ⊆ S ∧ a.1.support.card ≤ j)

theorem mem_clip {P : Col} {a : ℚ} :
    (c,a) ∈ clip S j P ↔ (c,a) ∈ P ∧ Valid S j c := by
  rw [clip,List.mem_filter,decide_eq_true_eq]
  rfl

theorem clip_match (K Z : Type) [Field K] (f : u.Nodup) (g : v.Nodup) (s : v.toFinset ⊆ u.toFinset)
    (t : j ≤ k) (p : Valid v.toFinset j b) :
    parse K Z (clip v.toFinset j (balance L (vertices k b u))) =
      parse K Z (balance L (vertices j b v)) := by
  have h : Valid u.toFinset k b := ⟨p.1.trans s,p.2.trans t⟩
  have e : ∀ a : Index × ℚ, a ∈ clip v.toFinset j (balance L (vertices k b u)) ↔
      a ∈ balance L (vertices j b v) := by
    rintro ⟨c,w⟩
    rw [mem_clip,member f h,member g p]
    exact ⟨fun ⟨⟨a,q,_,y⟩,r⟩ => ⟨a,q,r,y⟩,
      fun ⟨a,q,r,y⟩ => ⟨⟨a,q,⟨r.1.trans s,r.2.trans t⟩,y⟩,r⟩⟩
  apply parse_perm
  exact (List.perm_ext_iff_of_nodup (((distinct f h.2).filter _).filter _)
    ((distinct g p.2).filter _)).mpr e

theorem clip_empty (f : u.Nodup) (h : Valid u.toFinset k b) (p : ¬ Valid S j b) :
    clip S j (balance L (vertices k b u)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨c,a⟩ m
  obtain ⟨q,r⟩ := mem_clip.mp m
  obtain ⟨_,_,_,l⟩ := (member f h).mp q
  have d : b.support ⊆ c.support := Finsupp.support_mono (fun i => (l i).1)
  exact p ⟨d.trans r.1,(card_le_card d).trans r.2⟩

theorem box_down (g : v.Nodup) (s : v.toFinset ⊆ u.toFinset) (f : u.Nodup) (t : j ≤ k)
    (p : b ∈ box j r v) : b ∈ box k r u := by
  obtain ⟨h,a⟩ := (mem_box g).mp p
  refine (mem_box f).mpr ⟨⟨h.1.trans s,h.2.trans t⟩,fun i _ => ?_⟩
  by_cases e : i ∈ v
  · exact a i e
  have y : i ∉ b.support := fun m => e (List.mem_toFinset.mp (h.1 m))
  exact (Finsupp.notMem_support_iff.mp y).le.trans (Nat.zero_le _)

theorem space_clip (K Z : Type) [Field K] (f : u.Nodup) (g : v.Nodup) (s : v.toFinset ⊆ u.toFinset)
    (t : j ≤ k) :
    space K Z ((matrix L k r u).map (clip v.toFinset j)) =
      space K Z (matrix L j r v) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨P,m,rfl⟩
    obtain ⟨Q,a,rfl⟩ := List.mem_map.mp m
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp a
    obtain ⟨p,q⟩ := (mem_box f).mp h
    by_cases e : Valid v.toFinset j b
    · rw [clip_match K Z f g s t e]
      have d := (mem_box (b:=b) (r:=r) g).mpr
        ⟨e,fun i y => q i (List.mem_toFinset.mp (s (List.mem_toFinset.mpr y)))⟩
      exact space_mem K Z (List.mem_map.mpr ⟨b,d,rfl⟩)
    rw [clip_empty f p e,parse]
    exact Submodule.zero_mem _
  apply Submodule.span_le.mpr
  rintro x ⟨P,m,rfl⟩
  obtain ⟨b,h,rfl⟩ := List.mem_map.mp m
  rw [←clip_match K Z f g s t ((mem_box g).mp h).1]
  exact space_mem K Z (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨b,box_down g s f t h,rfl⟩,rfl⟩)

def block (F : List Col) (S : Finset ℕ) (j : ℕ) :=
  accepts (F.map (clip S j)) [(0,1)]

theorem block_eq (f : u.Nodup) (g : v.Nodup) (s : v.toFinset ⊆ u.toFinset)
    (t : j ≤ k) :
    block (matrix L k r u) v.toFinset j = rejects L j r v := by
  apply Bool.eq_iff_iff.mpr
  rw [block,rejects,accepts_iff ℚ Unit,accepts_iff ℚ Unit,space_clip ℚ Unit f g s t]
end Erdos1189.Phase
