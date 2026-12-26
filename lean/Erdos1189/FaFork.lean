import Erdos1189.FaJoin

/-! Any true fork has a partition which routes its hits correctly. The search
may use arbitrary marks in each group. Its soundness does not require the marks
found there to induce the original partition. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

def forkAnswers (k : ℕ) (D H : Mask) :=
  (pieces k D).biUnion fun i =>
    (range (i.1+1)).biUnion fun r =>
      (parts k D i).biUnion fun P => splitAnswers D H (block k D i) P i.1 r

variable {k p r : ℕ} {D H B P L : Mask} {o : Option ℕ} {a : Grid.Choice}

private theorem side_routed (ho : o ∈ probes D) (ha : Regular D a)
    (sol : Solves H (kept D o) a) (hp : P ⊆ D) (hl : L ⊆ H)
    (route : ∀ z ∈ L, ∀ d ∈ B, z % d = a d → d ∈ P) :
    o ∈ sideAnswers D L (D \ B) P (narrow (D \ B) a) := by
  refine side_of_hits ho (fun d hd => ha d (hp hd)) ?_
  intro z hz
  obtain ⟨d,hd,hit⟩ := sol z (hl hz)
  obtain ⟨hd,pass⟩ := mem_filter.mp hd
  refine ⟨d, mem_filter.mpr ⟨?_,pass⟩,hit⟩
  by_cases hb : d ∈ B
  · exact mem_union_right _ (route z hz d hb hit)
  exact mem_union_left _ (mem_sdiff.mpr ⟨hd,hb⟩)

theorem split_complete (hb : B ⊆ D) (dvd : ∀ d ∈ B, p ∣ d)
    (ho : o ∈ probes D) (ha : Regular D a) (sol : Solves H (kept D o) a) (r : ℕ) :
    o ∈ splitAnswers D H B (smallSide B a p r) p r := by
  have he : Regular (D \ B) a := fun d hd => ha d (mem_sdiff.mp hd).1
  have hs : smallSide B a p r ⊆ B := filter_subset _ _
  have residue {z d : ℕ} (hd : d ∈ B) (hit : z % d = a d) : a d % p = z % p := by
    rw [← hit, Nat.mod_mod_of_dvd _ (dvd d hd)]
  refine mem_biUnion.mpr ⟨_,narrow_marks he,mem_inter.mpr ⟨?_,?_⟩⟩
  · refine side_routed ho ha sol (hs.trans hb) (filter_subset _ _) ?_
    intro z hz d hd hit
    exact mem_filter.mpr ⟨hd,by rw [residue hd hit]; exact (mem_filter.mp hz).2⟩
  refine side_routed ho ha sol (sdiff_subset.trans hb) sdiff_subset ?_
  intro z hz d hd hit
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  refine mem_sdiff.mpr ⟨hd,fun h => hn (mem_filter.mpr ⟨hz,?_⟩)⟩
  rw [← residue hd hit]
  exact (mem_filter.mp h).2

theorem fork_sound (h : o ∈ forkAnswers k D H) : totalAnswer D H o := by
  obtain ⟨i,_,h⟩ := mem_biUnion.mp h
  obtain ⟨r,_,h⟩ := mem_biUnion.mp h
  obtain ⟨P,hP,h⟩ := mem_biUnion.mp h
  exact split_sound (filter_subset _ _) (mem_parts.mp hP).1 h

theorem fork_complete (ho : o ∈ probes D) (ha : Regular D a)
    (sol : Solves H (kept D o) a) (hf : fork k D a) : o ∈ forkAnswers k D H := by
  obtain ⟨i,hi,r,hr,hp,hq⟩ := hf
  have hm : smallSide (block k D i) a i.1 r ∈ parts k D i :=
    mem_parts.mpr ⟨filter_subset _ _,hp,hq⟩
  refine mem_biUnion.mpr ⟨i,hi, mem_biUnion.mpr ⟨r,hr,mem_biUnion.mpr ⟨_,hm,?_⟩⟩⟩
  exact split_complete (filter_subset _ _) (fun _ hd => pieces_dvd hd) ho ha sol r

end
end Erdos1189.Fixed
