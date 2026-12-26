import Erdos1189.SweepCertificate
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}

/-! Finite words over position-dependent alphabets, represented as indices. -/

variable {a : ℕ → Finset ℕ}

def join (i : ℕ) (t : ℕ × Index) := step i t.1 + t.2

def opts (a : ℕ → Finset ℕ) : List ℕ → Finset Index
  | [] => {0}
  | i::u => ((a i) ×ˢ opts a u).image (join i)

theorem off (s : b.support ⊆ u.toFinset) (f : i ∉ u) : b i = 0 :=
  Finsupp.notMem_support_iff.mp (fun m => f (List.mem_toFinset.mp (s m)))

theorem joined (s : b i = 0) : join i (n,b) i = n := by simp [join,s]

theorem joined_off (f : i ≠ j) : join i (n,b) j = b j := by simp [join,step_off f]

theorem opts_iff (d : u.Nodup) :
    b ∈ opts a u ↔ b.support ⊆ u.toFinset ∧ ∀ i ∈ u, b i ∈ a i := by
  induction u generalizing b with
  | nil => simp [opts]
  | cons i u ih =>
    obtain ⟨f,n⟩ := List.nodup_cons.mp d
    rw [opts,mem_image]
    constructor
    · rintro ⟨⟨t,c⟩,q,rfl⟩
      obtain ⟨m,h⟩ := mem_product.mp q
      obtain ⟨s,w⟩ := (ih n).mp h
      constructor
      · intro j y
        by_cases e : i = j
        · simp [←e]
        have v := (Finsupp.mem_support_iff.mp y)
        rw [joined_off e] at v
        exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp
          (s (Finsupp.mem_support_iff.mpr v))))
      intro j y
      rcases List.mem_cons.mp y with rfl|l
      · rw [joined (off s f)]
        exact m
      rw [joined_off (show i ≠ j from fun d => f (d.symm ▸ l))]
      exact w _ l
    rintro ⟨s,v⟩
    refine ⟨(b i,b.erase i),mem_product.mpr ⟨v _ List.mem_cons_self,(ih n).mpr ⟨?_,?_⟩⟩,?_⟩
    · intro j w
      rw [Finsupp.support_erase,mem_erase] at w
      exact List.mem_toFinset.mpr ((List.mem_cons.mp
        (List.mem_toFinset.mp (s w.2))).resolve_left w.1)
    · intro j m
      have g : j ≠ i := fun e => f (e ▸ m)
      rw [Finsupp.erase_ne g]
      exact v _ (List.mem_cons_of_mem _ m)
    exact Finsupp.single_add_erase i b

theorem join_inj (d : u.Nodup) (f : i ∉ u) (a : ℕ → Finset ℕ) :
    Set.InjOn (join i) ↑((a i) ×ˢ opts a u) := by
  rintro ⟨m,b⟩ q ⟨n,c⟩ t e
  have g : b i = 0 := off ((opts_iff d).mp (mem_product.mp q).2).1 f
  have h : c i = 0 := off ((opts_iff d).mp (mem_product.mp t).2).1 f
  have l := congrArg (fun w : Index => w i) e
  change join i (m,b) i = join i (n,c) i at l
  rw [joined g,joined h] at l
  subst n
  exact Prod.ext rfl (add_left_cancel (show step i m + b = step i m + c from e))

end
end Erdos1189.Tape
