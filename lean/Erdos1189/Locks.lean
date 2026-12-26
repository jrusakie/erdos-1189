import Erdos1189.Slide

/-! A local test for replacing a largest label.
A shorter generator obstructs the move precisely by reserving
one of its slots, with all the other slots matched off the peak. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A B C S : Mask} {d x n k q : ℕ} {F : Collection}

theorem Leads.add (h : Leads (C.erase q) B) (dv : d ∣ q) (nd : d ∉ B) :
    Leads C (insert d B) := by
  obtain ⟨f,inj,ok⟩ := h.route
  let g (c : ℕ) := if c = q then d else f c
  apply Route.leads (f:=g)
  constructor
  · intro a ha b hb eq
    by_cases h : a = q <;> by_cases i : b = q <;>
      simp only [g,h,i,ite_true,ite_false] at eq
    · exact h.trans i.symm
    · exact False.elim (nd (eq.symm ▸ (ok _ (mem_erase.mpr ⟨i,hb⟩)).1))
    · exact False.elim (nd (eq ▸ (ok _ (mem_erase.mpr ⟨h,ha⟩)).1))
    · exact inj (show a ∈ C.erase q from mem_erase.mpr ⟨h,ha⟩)
        (show b ∈ C.erase q from mem_erase.mpr ⟨i,hb⟩) eq
  · intro a ha
    by_cases h : a = q
    · subst a
      rw [show g q = d from ite_eq_left rfl]
      exact ⟨mem_insert_self _ _,dv⟩
    · rw [show g a = f a from ite_eq_right h]
      have m := ok _ (mem_erase.mpr ⟨h,ha⟩)
      exact ⟨mem_insert_of_mem m.1,m.2⟩

theorem Leads.reserve (h : Leads C (insert d B)) (fail : ¬Leads C B) :
    ∃ q ∈ C, d ∣ q ∧ Leads (C.erase q) B := by
  obtain ⟨f,inj,ok⟩ := h.route
  have some : ∃ q ∈ C, f q = d := by
    by_contra! no
    apply fail
    exact Route.leads (f:=f) ⟨inj,fun c mc =>
      ⟨(mem_insert.mp (ok c mc).1).resolve_left (no c mc),(ok c mc).2⟩⟩
  obtain ⟨q,m,rfl⟩ := some
  refine ⟨q,m,(ok _ m).2,Route.leads (f:=f) ⟨inj.mono (show (↑(C.erase q) : Set ℕ) ⊆ C
    from erase_subset _ _),?_⟩⟩
  intro c mc
  obtain ⟨ne,inC⟩ := mem_erase.mp mc
  exact ⟨(mem_insert.mp (ok c inC).1).resolve_left (fun e => ne (inj inC m e)),(ok c inC).2⟩

def reserved (F : Collection) (k : ℕ) (B : Mask) : Mask :=
  (F.filter fun C => C.card < k).biUnion fun C =>
    C.filter fun q => Leads (C.erase q) B

theorem mem_reserved : q ∈ reserved F k B ↔
    ∃ C ∈ F, C.card < k ∧ q ∈ C ∧ Leads (C.erase q) B := by
  simp [reserved,and_assoc]

def prevents (F : Collection) (k : ℕ) (B : Mask) (d : ℕ) :=
  ∃ q ∈ reserved F k B, d ∣ q

instance (F k B d) : Decidable (prevents F k B d) := by unfold prevents; infer_instance

theorem prevents_iff (m : A ∈ tips k F) (nd : d ∉ A) :
    prevents (basis F) k (A.erase x) d ↔
      ∃ C ∈ basis F, C.card < k ∧ Leads C (shift A x d) := by
  constructor
  · rintro ⟨q,r,dv⟩
    obtain ⟨C,c,lt,_,h⟩ := mem_reserved.mp r
    exact ⟨_,c,lt,h.add dv (fun e => nd (mem_of_mem_erase e))⟩
  · rintro ⟨C,c,lt,h⟩
    obtain ⟨b,e⟩ := mem_filter.mp m
    have no : ¬Leads C (A.erase x) := by
      intro g
      have u := (mem_basis.mp b).2 C (mem_basis.mp c).1 (g.trans (sub_leads (erase_subset _ _)))
      exact lt.not_ge (e.symm.le.trans u.card)
    obtain ⟨q,r,v,hh⟩ := (show Leads C (insert d (A.erase x)) from h).reserve no
    exact ⟨q,mem_reserved.mpr ⟨C,c,lt,r,hh⟩,v⟩

def Locked (k x : ℕ) (F : Collection) :=
  ∀ A ∈ tips k F, x ∈ A ∧ ∀ d ∈ Ico 2 x, d ∣ x → d ∉ A →
    prevents (basis F) k (A.erase x) d

instance (k x F) : Decidable (Locked k x F) := by unfold Locked; infer_instance

end Erdos1189.Transport
