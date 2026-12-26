import Erdos1189.CrossSelect
namespace Erdos1189.Cross
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep Erdos1189.Adaptive
variable {R K : Type} [Field R] [Field K] {Z : Type} {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e : Index} {ξ : K} {C : Col}
    {a t : List Index} {H : Finset Index} {P : Collection}
variable {A₀ B F V W : Raw R} {φ : R →+* K} {z : R}

/-! Bridge a failed transposed search to the independence theorem.
Only exact-support columns enter this implication. -/

noncomputable section
open scoped Classical

def assembled (φ : R →+* K) (r : ℕ) (A : Raw R) :=
  Span.extend (fun e _ => line K r e) (readOver φ Unit A)

theorem entries (φ : R →+* K) (a : atSupport S k r e) (b : Index) (l : List Unit) :
    line K r e (b,l) = if along S r b ∧ l = [] then φ (tick R r e b) else 0 := by
  by_cases y : l = []
  · subst l
    rw [Adaptive.at_key]
    by_cases q : shape r e b
    · have h : ∀ i, b i ≤ r := fun i => (q i).1
      rw [tick,ite_eq_left (tick_iff.mpr q)]
      simp [q,a.2,along,h]
    simp [q,tick,tick_iff]
  rw [ite_eq_right (fun g => y g.2),line]
  generalize localRow _ _ = C
  induction C with
  | nil => simp [parse]
  | cons a C ih =>
    rcases a with ⟨a,v⟩
    simp [parse,ih,cell,Ne.symm y]

theorem entry_of_sum (φ : R →+* K) (x : confined (atSupport S k r) B)
    (b : Index) (l : List Unit) :
    assembled φ r B (b,l) = if along S r b ∧ l = [] then φ (byRow r b B) else 0 := by
  induction B with
  | nil => simp [assembled,readOver,byRow,dot_nil]
  | cons p B ih =>
    rcases p with ⟨e,v⟩
    have d := x e List.mem_cons_self
    have g := ih (fun i h => x i (List.mem_cons_of_mem _ h))
    rw [show assembled φ r ((e,v)::B) = φ v • line K r e + assembled φ r B by
      simp [assembled,readOver],Finsupp.add_apply,Finsupp.smul_apply,entries φ d,g]
    by_cases z : along S r b ∧ l = []
    · simp [ite_eq_left z,byRow,dot]
    simp [ite_eq_right z]

theorem isolates (φ : R →+* K) (l : Reader K) (x : confined (atSupport S k r) B)
    (h : ∀ a, atSupport S k r a → l (line K r a) = if e = a then 1 else 0) :
    l (assembled φ r B) = φ (weight B e) := by
  induction B with
  | nil => simp [assembled,readOver,Adaptive.weight,amount]
  | cons p B ih =>
    rcases p with ⟨i,v⟩
    have g := ih (fun a m => x a (List.mem_cons_of_mem _ m))
    rw [show assembled φ r ((i,v)::B) = φ v • line K r i + assembled φ r B by
      simp [assembled,readOver],map_add,map_smul,h _ (x i List.mem_cons_self),g]
    by_cases q : e = i <;> simp [q,Adaptive.weight,amount]

theorem wins (η : IsPrimitiveRoot ξ (period U)) (v : ∀ i ∈ U, 1 < i)
    (φ : R →+* K) (s : S ⊆ U) (x : confined (atSupport S k (k+1)) B)
    (p : weight B e ≠ 0) (g : ∀ b, along S (k+1) b → byRow (k+1) b B = 0) :
    IsCoveringSet S := by
  have a := on_key x p
  have q : ∀ i, atSupport S k (k+1) i → i ∈ ledger U k (k+1) :=
    fun _ h => ((old_iff s v).mp h.1).1
  by_contra t
  obtain ⟨l,j,w⟩ := independent η v (q _ a) (by rwa [a.2])
  have z : assembled φ (k+1) B = 0 := by
    ext ⟨b,y⟩
    rw [entry_of_sum φ x,Finsupp.zero_apply]
    split
    next u => rw [g b u.1,map_zero]
    rfl
  have f := isolates (e:=e) φ l x (fun i m => by
    by_cases d : e = i
    · subst i; simp [j]
    simp [d,w i (q i m) (Ne.symm d)])
  rw [z,map_zero] at f
  exact p (φ.injective (by rw [←f,map_zero]))

end

end Erdos1189.Cross
