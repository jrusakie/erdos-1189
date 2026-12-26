import Erdos1189.AllCorners
/-! Read a rational functional on projected cubes. -/
namespace Erdos1189.Pattern
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {u v : List ℕ} {S T U D : Finset ℕ}
    {L k m i j n r d : ℕ} {b c : Index} {a g : ℕ → ℕ} {f p : Index → ℚ}

open Erdos1189.Phase

abbrev Form := Chain ℚ Unit →ₗ[ℚ] ℚ

def trim (L k : ℕ) (f : Index → ℚ) (b : Index) :=
  if b.support.card ≤ k ∧ L ∣ load L b then f b else 0

def listen (l : Form) (b : Index) := l (cell b [])

theorem too_wide (h : ¬b.support.card ≤ k) :
    close (trim L k f) u b = 0 := by
  induction u generalizing b with
  | nil => simp [close,trim,h]
  | cons i u ih =>
    have p : ¬ (b+step i 1).support.card ≤ k := by
      rw [plus_support]
      exact fun q => h ((card_le_card subset_union_left).trans q)
    rw [close,ih h,ih p,add_zero]

theorem equiv_vertices (k : ℕ) (b : Index) (u : List ℕ) :
    parse ℚ Unit (vertices k b u) =
      product (fun _ _ => (-1:ℚ)) k () u (cell b []) := by
  induction u with
  | nil => simp [vertices,parse]
  | cons i u ih => rw [vertices_cons,product_cons,ih]

theorem listen_cube (l : Form) (h : b.support.card ≤ k) :
    l (parse ℚ Unit (balance L (vertices k b u))) =
      close (trim L k (listen l)) u b := by
  induction u generalizing b with
  | nil =>
    rw [read_balance,equiv_vertices,product_nil,project_cell,close,trim]
    by_cases v : L ∣ load L b <;> simp [h,v,listen]
  | cons i u ih =>
    rw [read_balance,equiv_vertices,product_cons,factor_apply,neg_smul,one_smul,sub_neg_eq_add,
        map_add,map_add,bump_product,bump_cell,close,add_comm]
    have p := ih h
    rw [read_balance,equiv_vertices] at p
    rw [p]
    split
    next t =>
      have q := ih t
      rw [read_balance,equiv_vertices] at q
      rw [q]
    next e =>
      rw [map_zero,map_zero,map_zero,too_wide e]

theorem vanished (l : Form) (d : u.Nodup) :
    Flat (trim L k (listen l)) u r ↔
      space ℚ Unit (matrix L k r u) ≤ LinearMap.ker l := by
  constructor
  · intro h
    apply Submodule.span_le.mpr
    rintro x ⟨P,m,rfl⟩
    obtain ⟨b,t,rfl⟩ := List.mem_map.mp m
    obtain ⟨p,q⟩ := (mem_box d).mp t
    apply LinearMap.mem_ker.mpr
    rw [listen_cube l p.2]
    exact h _ ⟨p.1,q⟩
  · intro h b e
    by_cases p : b.support.card ≤ k
    · have a := (mem_box (b:=b) (k:=k) (r:=r) d).mpr ⟨⟨e.1,p⟩,e.2⟩
      rw [←listen_cube l p]
      exact LinearMap.mem_ker.mp (h (space_mem ℚ Unit (List.mem_map.mpr ⟨b,a,rfl⟩)))
    exact too_wide p
end
end Erdos1189.Pattern
