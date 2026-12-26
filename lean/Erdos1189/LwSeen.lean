import Erdos1189.GaScore

/-! Record the hit labels actually encountered by the point scan.
A second hit stops the scan without inspecting the remaining rows. -/
namespace Erdos1189.Sieved.Meter.Point
open Finset Grid Fixed

def afterFirst (z : ℕ) (a : Grid.Choice) (d : ℕ) : List ℕ → Mask
  | [] => {d}
  | e :: ds => if z % e = a e then {d,e} else afterFirst z a d ds

def seen (z : ℕ) (a : Grid.Choice) : List ℕ → Mask
  | [] => ∅
  | d :: ds => if z % d = a d then afterFirst z a d ds else seen z a ds

/-- This computation has no access to the point, the marks or the original list. -/
def recover (H : Mask) (F : Ga.Flags) : Ga.Flags :=
  F.filter fun o => ∃ d ∈ H, o ≠ some d

variable {d e : ℕ} {ds : List ℕ}

private theorem one (d : ℕ) (F : Ga.Flags) : recover {d} F = F.erase (some d) := by
  ext o
  simp [recover,and_comm]

private theorem two (h : d ≠ e) (F : Ga.Flags) : recover {d,e} F = F := by
  ext o
  rw [recover,mem_filter]
  refine ⟨And.left,fun m => ⟨m,?_⟩⟩
  by_cases g : o = some d
  · exact ⟨e,by simp,fun eq => h (Option.some.inj (g.symm.trans eq))⟩
  exact ⟨d,mem_insert_self ..,g⟩

theorem second_eq (hd : d ∉ ds) (z : ℕ) (a : Grid.Choice) (F : Ga.Flags) :
    Ga.second z a F d ds = recover (afterFirst z a d ds) F := by
  induction ds with
  | nil => rw [Ga.second,afterFirst,one]
  | cons e ds ih =>
    obtain ⟨ne,out⟩ := not_or.mp (mt List.mem_cons.mpr hd)
    by_cases hit : z % e = a e
    · rw [Ga.second,afterFirst,ite_eq_left hit,ite_eq_left hit,two ne]
    rw [Ga.second,afterFirst,ite_eq_right hit,ite_eq_right hit,ih out]

theorem seek_eq (nd : ds.Nodup) (z : ℕ) (a : Grid.Choice) (F : Ga.Flags) :
    Ga.seek z a F ds = recover (seen z a ds) F := by
  induction ds with
  | nil => simp [Ga.seek,seen,recover]
  | cons d ds ih =>
    obtain ⟨hd,h⟩ := List.nodup_cons.mp nd
    by_cases hit : z % d = a d
    · rw [Ga.seek,seen,ite_eq_left hit,ite_eq_left hit,second_eq hd]
    rw [Ga.seek,seen,ite_eq_right hit,ite_eq_right hit,ih h]

private theorem afterFirst_spec {z : ℕ} {a : Grid.Choice} (hit : z % d = a d)
    (ds : List ℕ) :
    (afterFirst z a d ds).card ≤ 2 ∧
      ∀ i ∈ afterFirst z a d ds, i ∈ d :: ds ∧ z % i = a i := by
  induction ds with
  | nil => simp [afterFirst,hit]
  | cons e ds ih =>
    by_cases h : z % e = a e
    · rw [afterFirst,ite_eq_left h]
      refine ⟨card_le_two,?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl | m
      · exact ⟨List.mem_cons_self,hit⟩
      obtain rfl := mem_singleton.mp m
      exact ⟨List.mem_cons_of_mem _ List.mem_cons_self,h⟩
    rw [afterFirst,ite_eq_right h]
    refine ⟨ih.1,fun i hi => ⟨?_,(ih.2 i hi).2⟩⟩
    rcases List.mem_cons.mp (ih.2 i hi).1 with rfl | m
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)

theorem seen_spec (z : ℕ) (a : Grid.Choice) (ds : List ℕ) :
    (seen z a ds).card ≤ 2 ∧ ∀ i ∈ seen z a ds, i ∈ ds ∧ z % i = a i := by
  induction ds with
  | nil => simp [seen]
  | cons d ds ih =>
    by_cases hit : z % d = a d
    · rw [seen,ite_eq_left hit]
      exact afterFirst_spec hit ds
    rw [seen,ite_eq_right hit]
    exact ⟨ih.1,fun i hi => ⟨List.mem_cons_of_mem _ (ih.2 i hi).1,(ih.2 i hi).2⟩⟩

end Erdos1189.Sieved.Meter.Point
