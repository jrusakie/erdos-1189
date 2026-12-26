import Erdos1189.EncodedGrid
/-! Sparse columns over a field. Elimination works unchanged on extension of scalars. -/
namespace Erdos1189.Span
open Finset
variable {Z R K : Type} [Field R] [Field K] {b c : Index}
abbrev Raw (R : Type) := List (Index × R)
abbrev Col := Raw ℚ
variable {P Q : Raw R}

def amount (b : Index) : Raw R → R
  | [] => 0
  | (c,t)::l => (if b = c then t else 0) + amount b l

variable (φ : R →+* K)

noncomputable def readOver (Z : Type) : Raw R → Chain K Z
  | [] => 0
  | (b,t)::l => φ t • cell b [] + readOver Z l

theorem at_key (P : Raw R) (b : Index) : readOver φ Z P (b,[]) = φ (amount b P) := by
  induction P with
  | nil => simp [readOver, amount]
  | cons p P ih =>
    rcases p with ⟨c,t⟩
    by_cases h : b = c
    · subst c; simp [amount,readOver,ih,cell]
    · simp [amount,readOver,ih,h,cell,Finsupp.single_eq_of_ne]

theorem off_key (P : Raw R) (b : Index) (z : Z) (l : List Z) :
    readOver φ Z P (b,z::l) = 0 := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    rcases p with ⟨c,t⟩
    simp [readOver,ih,cell]

theorem read_equal {P Q : Raw R} (h : ∀ b, amount b P = amount b Q) : readOver φ Z P = readOver φ Z Q := by
  ext ⟨b,l⟩
  cases l
  · rw [at_key,at_key,h]
  · rw [off_key,off_key]

theorem absent_amount (e : b ∉ P.map Prod.fst) : amount b P = 0 := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    rcases p with ⟨c,t⟩
    simp only [List.map_cons,List.mem_cons,not_or] at e
    rw [amount,ih e.2,ite_eq_right e.1,add_zero]

variable [DecidableEq R]

def pack (P : Raw R) : Raw R :=
  ((P.map Prod.fst).dedup.filter (fun b => decide (amount b P ≠ 0))).map fun b => (b,amount b P)

omit [DecidableEq R] in
theorem read_pack (D : List Index) (h : D.Nodup) (f : Index → R) (b : Index) :
    amount b (D.map (fun d => (d,f d))) = if b ∈ D then f b else 0 := by
  induction D with
  | nil => simp [amount]
  | cons d D ih =>
    obtain ⟨m,e⟩ := List.nodup_cons.mp h
    rw [List.map_cons,amount,ih e]
    by_cases v : b = d
    · subst d; simp [m]
    · simp [v]

theorem read_pack_eq (Z : Type) (P : Raw R) : readOver φ Z (pack P) = readOver φ Z P := by
  apply read_equal
  intro b
  rw [pack,read_pack _ (List.Nodup.filter _ (List.nodup_dedup _))]
  by_cases t : b ∈ P.map Prod.fst
  · by_cases s : amount b P = 0 <;> simp [s,t]
  · simp [absent_amount t]

def deduct (P : Raw R) (v : R) (Q : Raw R) : Raw R :=
  pack (P ++ Q.map fun a => (a.1,-v*a.2))

omit [DecidableEq R] in
theorem read_append (Z : Type) (P Q : Raw R) :
    readOver φ Z (P++Q) = readOver φ Z P + readOver φ Z Q := by
  induction P with
  | nil => simp [readOver]
  | cons p P ih => rcases p with ⟨_,_⟩; rw [List.cons_append,readOver,readOver,ih,add_assoc]

theorem read_deduct (Z : Type) (P Q : Raw R) (v : R) :
    readOver φ Z (deduct P v Q) = readOver φ Z P - φ v • readOver φ Z Q := by
  rw [deduct,read_pack_eq,read_append,sub_eq_add_neg,←neg_smul]
  congr 1
  induction Q with
  | nil => simp [readOver]
  | cons p Q ih =>
    rcases p with ⟨b,t⟩
    rw [List.map_cons,readOver,readOver,ih,smul_add,map_mul,map_neg,mul_smul]


def locate (P : Raw R) := (P.map Prod.fst).find? fun b => decide (amount b P ≠ 0)

def indexOf (P : Raw R) := (locate P).getD 0

def cancel (P Q : Raw R) :=
  let b := indexOf P
  deduct Q (amount b Q / amount b P) P

theorem locate_none (Z : Type) : locate P = none ↔ readOver φ Z P = 0 := by
  constructor
  · intro h
    change readOver φ Z P = readOver φ Z []
    apply read_equal
    intro b
    rw [amount]
    by_cases v : b ∈ P.map Prod.fst
    · simpa using List.find?_eq_none.mp h b v
    exact absent_amount v
  · intro h
    apply List.find?_eq_none.mpr
    intro b _
    have eq := at_key (Z:=Z) φ P b
    rw [h,Finsupp.zero_apply] at eq
    simp [show amount b P = 0 by simpa only [map_eq_zero] using eq.symm]

theorem index_nonzero (h : readOver φ Z P ≠ 0) : amount (indexOf P) P ≠ 0 := by
  cases v : locate P with
  | none => exact (h ((locate_none φ Z).mp v)).elim
  | some b =>
    simpa [indexOf,v] using List.find?_some v

/-! The raw combinatorial columns have rational entries. Parsing them
in any characteristic does not presuppose a homomorphism from ℚ. -/
variable (K : Type) [Field K]

noncomputable def parse (Z : Type) : Col → Chain K Z
  | [] => 0
  | (b,t)::l => (t : K) • cell b [] + parse Z l

theorem parse_append (Z : Type) (P Q : Col) :
    parse K Z (P++Q) = parse K Z P + parse K Z Q := by
  induction P with
  | nil => simp [parse]
  | cons p P ih => rcases p with ⟨_,_⟩; rw [List.cons_append,parse,parse,ih,add_assoc]

theorem parse_perm (Z : Type) {P Q : Col} (h : P.Perm Q) :
    parse K Z P = parse K Z Q := by
  induction h with
  | nil => rfl
  | cons a _ h => rcases a with ⟨_,_⟩; rw [parse,parse,h]
  | swap a b _ =>
    rcases a with ⟨_,_⟩
    rcases b with ⟨_,_⟩
    rw [parse,parse,parse,parse,add_left_comm]
  | trans _ _ f g => exact f.trans g

variable [CharZero K]

theorem parse_cast (Z : Type) (P : Col) :
    parse K Z P = readOver (Rat.castHom K) Z P := by
  induction P with
  | nil => rfl
  | cons a _ h => rcases a with ⟨_,_⟩; rw [parse,readOver,h]; rfl

theorem parse_pack (Z : Type) (P : Col) : parse K Z (pack P) = parse K Z P := by
  rw [parse_cast,read_pack_eq,parse_cast]

theorem parse_equal {P Q : Col} (h : ∀ b, amount b P = amount b Q) : parse K Z P = parse K Z Q := by
  rw [parse_cast,parse_cast,read_equal _ h]

theorem parse_deduct (Z : Type) (P Q : Col) (v : ℚ) :
    parse K Z (deduct P v Q) = parse K Z P - (v : K) • parse K Z Q := by
  rw [parse_cast,read_deduct,parse_cast,parse_cast]
  rfl

end Erdos1189.Span
