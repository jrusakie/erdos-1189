import Erdos1189.ProfileHarvest
namespace Erdos1189.Profile
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
open Transport Transport.Direct
variable {y : ℕ} {w : Index → FieldAt k} {F : Collection}
variable {f : ℕ → Mask} {Q : Mask → Prop} [DecidablePred Q] {B : Raw R} {M : List Index}
    {G : Mask} {y₀ : Index}

/-! Public query. The possibly enormous family of literal prohibitions
will appear in a correctness statement only. -/

variable [DecidableEq R]

def letters (r : ℕ) (_ : ℕ) := List.range (r+2)

def query (U : Mask) (k r : ℕ) (Q : Mask → Prop) [DecidablePred Q]
    (f : ℕ → Mask) (B : Raw R) :=
  let v := harvest R f (period U) r (Adaptive.active B) (letters r) (U.sort (· ≤ ·))
  (v.filter fun b => decide (eligible Q (period U) k b ∧
    Search.bill r (Adaptive.active B) (Adaptive.weight B) b ≠ target R b)).head?

def represents (Q : Mask → Prop) (U : Mask) (P : Collection) :=
  ∀ S ⊆ U, Q S ↔ unblocked P S

omit [DecidablePred Q] in
theorem rows (t : represents Q U P) :
    e ∈ Search.spells (letters r) (U.sort (· ≤ ·)) ∧
      eligible Q (period U) k e ↔ Global.openRow U k r P e := by
  simp only [Search.spells,Tape.opts_iff (sort_nodup _ _),letters,sort_toFinset,mem_sort,
    List.mem_toFinset,List.mem_range,Nat.lt_succ_iff,eligible,Global.openRow,entry_iff,On,Valid]
  constructor
  · rintro ⟨⟨a,g⟩,s,v,p⟩
    exact ⟨⟨⟨a,s⟩,g,v⟩,(t _ a).mp p⟩
  rintro ⟨⟨⟨a,s⟩,g,v⟩,p⟩
  exact ⟨⟨a,g⟩,s,v,(t _ a).mpr p⟩

theorem correct (d : respects f Q) (t : represents Q U P) :
    match query U k r Q f B with
    | none => confirms k r U P (Adaptive.weight B)
    | some e => Global.openRow U k r P e ∧ amountDue r (Adaptive.weight B) e ≠ target R e := by
  have m := Adaptive.finite B
  unfold query
  dsimp only
  generalize z : List.filter _ _ = a
  cases a with
  | nil =>
    intro e g h
    obtain ⟨v,l⟩ := (rows t).mpr (show Global.openRow U k r P e from ⟨g,h⟩)
    by_contra x
    obtain ⟨b,y,u,_,q⟩ := cheaper d (sort_nodup _ _) m v (y':=0) (by simp)
      (by rw [add_zero]; exact l)
      (by rw [add_zero,Adaptive.shortfall,sub_ne_zero]; exact Ne.symm x)
    rw [add_zero] at u
    rw [add_zero,Adaptive.shortfall,sub_ne_zero] at q
    have j := (List.mem_filter (p:=fun b => decide (eligible Q (period U) k b ∧
      Search.bill r (Adaptive.active B) (Adaptive.weight B) b ≠ target R b))).mpr
      ⟨y,by rw [decide_eq_true_eq,Search.bill_due m]; exact ⟨u,q.symm⟩⟩
    rw [z] at j
    exact List.not_mem_nil j
  | cons e a =>
    have j := z.symm ▸ (List.mem_cons_self (a:=e) (l:=a))
    obtain ⟨x,g⟩ := List.mem_filter.mp j
    rw [decide_eq_true_eq,Search.bill_due m] at g
    exact ⟨(rows t).mp ⟨legal x,g.1⟩,g.2⟩

end Erdos1189.Profile
