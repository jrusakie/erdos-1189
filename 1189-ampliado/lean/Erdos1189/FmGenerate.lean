import Erdos1189.FmQuota

namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

variable {k d : ℕ} {D : Mask} {c b : Piece → ℕ} {a : Grid.Choice} {ds : List ℕ}

namespace Fm

theorem cube_zero {α : Type} {D : Finset α} {A : α → Mask} {d : α} {a : α → ℕ}
    (h : a ∈ cube D A) (hd : d ∉ D) : a d = 0 := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp h
  change (if e : d ∈ D then u ⟨d,e⟩ else default) = 0
  rw [dite_eq_right hd]
  rfl

theorem narrow_zero (a : Grid.Choice) (hd : d ∉ D) : narrow D a d = 0 := by
  exact cube_zero (A:=fun i => {a i}) (narrow_mem fun _ _ => mem_singleton_self _) hd

theorem narrow_self (z : ∀ i ∉ D, a i = 0) : narrow D a = a := by
  funext i
  by_cases e : i ∈ D
  · exact narrow_on a e
  exact (narrow_zero a e).trans (z i e).symm

theorem narrow_update (a : Grid.Choice) (D : Mask) (d : ℕ) :
    Function.update (narrow D a) d (a d) = narrow (insert d D) a := by
  funext i
  by_cases e : i = d
  · subst i
    rw [Function.update_self,narrow_on a (mem_insert_self ..)]
  rw [Function.update_of_ne e]
  by_cases m : i ∈ D
  · rw [narrow_on a m,narrow_on a (mem_insert_of_mem m)]
  rw [narrow_zero a m,narrow_zero a (show i ∉ insert d D by simp [e,m])]

theorem generate_sound (nd : ds.Nodup) (h : a ∈ generate k c ds b) :
    Valid k ds.toFinset c b a ∧ ∀ i ∉ ds.toFinset, a i = 0 := by
  induction ds generalizing b a with
  | nil =>
    rw [generate,mem_singleton] at h
    subst a
    simp [Valid,Regular,spent,block]
  | cons d ds ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    have hd : d ∉ ds.toFinset := by simpa using ne
    obtain ⟨r,m,t⟩ := mem_biUnion.mp h
    obtain ⟨f,g,rfl⟩ := mem_image.mp t
    obtain ⟨v,z⟩ := ih nd g
    rw [List.toFinset_cons]
    constructor
    · rw [valid_insert hd,Function.update_self]
      exact ⟨m,v.transfer fun i hi =>
        Function.update_of_ne (show i ≠ d by rintro rfl; contradiction) _ _⟩
    intro i hi
    have e : i ≠ d := fun eq => hi (mem_insert.mpr (.inl eq))
    rw [Function.update_of_ne e]
    exact z i (fun m => hi (mem_insert_of_mem m))

theorem generate_complete (nd : ds.Nodup) (v : Valid k ds.toFinset c b a) :
    narrow ds.toFinset a ∈ generate k c ds b := by
  induction ds generalizing b with
  | nil =>
    rw [generate,mem_singleton]
    exact funext fun _ => narrow_zero a (by simp)
  | cons d ds ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    have hd : d ∉ ds.toFinset := by simpa using ne
    rw [List.toFinset_cons] at v ⊢
    obtain ⟨m,r⟩ := (valid_insert hd).mp v
    exact mem_biUnion.mpr ⟨a d,m,mem_image.mpr ⟨_,ih nd r,narrow_update a _ d⟩⟩

end Fm

theorem mem_valMarks :
    a ∈ valMarks k D c ↔
      Fm.Valid k D c (fun _ => 2 * (threshold k - 1)) a ∧ ∀ i ∉ D, a i = 0 := by
  constructor
  · intro h
    simpa only [sort_toFinset] using Fm.generate_sound (sort_nodup D (· ≤ ·)) h
  rintro ⟨v,z⟩
  have t := Fm.generate_complete (sort_nodup D (· ≤ ·))
    (show Fm.Valid k (D.sort (· ≤ ·)).toFinset c (fun _ => 2 * (threshold k - 1)) a by
      rwa [sort_toFinset])
  rwa [sort_toFinset,Fm.narrow_self z] at t

theorem valMarks_zero (h : a ∈ valMarks k D c) : ∀ i ∉ D, a i = 0 :=
  (mem_valMarks.mp h).2

end
end Erdos1189.Fixed
