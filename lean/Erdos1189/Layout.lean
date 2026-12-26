import Erdos1189.Leaves
import Erdos1189.Tags

/-! Disjoint prime bands for the entire construction. -/
namespace Erdos1189.Supply
open Finset Box Box.Group
open scoped Classical
noncomputable section

variable {n : ℕ} {J I K L : Type}
  [Fintype J] [Fintype I] [Fintype K] [Fintype L]

structure Layout (n : ℕ) (J I K L : Type)
    [Fintype J] [Fintype I] [Fintype K] [Fintype L] where
  a : Portfolio n 70 J I
  b : Portfolio n 72 K L
  sel : (Option J ⊕ Option K) ↪ ↥(band n 40)
  ext : Bool ↪ ↥(band n 51)

theorem layout (hn : Rich n) :
    ∃ b c : ℕ, 0 < b ∧ 0 < c ∧
      Nonempty (Layout n (Fin b) (Fin (n^39)) (Fin c) (Fin (n^39))) := by
  obtain ⟨b,hb,⟨a⟩⟩ := portfolio hn (le_refl 70) (by decide)
  obtain ⟨c,hc,⟨d⟩⟩ := portfolio hn (a:=72) (by decide) (by decide)
  have size : Fintype.card (Option (Fin b) ⊕ Option (Fin c)) ≤ Fintype.card ↥(band n 40) := by
    rw [Fintype.card_sum,Fintype.card_option,Fintype.card_option,Fintype.card_coe]
    refine le_trans ?_ (hn.primes 40 (by decide) (by decide))
    have h := hn.absorb (show 4 ≤ n from (by decide : 4 ≤ 9600).trans hn.large)
      (by decide : 36 < 40-1)
    have := a.heads
    have := d.heads
    have := pow_pos hn.positive 36
    omega
  have two : Fintype.card Bool ≤ Fintype.card ↥(band n 51) := by
    rw [Fintype.card_bool,Fintype.card_coe]
    exact ((by decide : 2 ≤ 9600).trans hn.large).trans
      ((Nat.le_self_pow (by decide) _).trans (hn.primes 51 (by decide) (by decide)))
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le size
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le two
  exact ⟨b,c,hb,hc,⟨⟨a,d,s,e⟩⟩⟩

structure Span {V : Type} (q : V → ℕ) (n i j : ℕ) : Prop where
  inj : Function.Injective q
  prime : ∀ x, Nat.Prime (q x)
  le : ∀ x, n^i < q x ∧ q x ≤ n^j

theorem single {V : Type} {q : V → ℕ} {a : ℕ} (inj : Function.Injective q)
    (h : ∀ x, q x ∈ band n a) : Span q n a (a+1) :=
  ⟨inj,fun x => (mem_band.mp (h x)).1,fun x => (mem_band.mp (h x)).2⟩

theorem Span.concat {V W : Type} {q : V → ℕ} {p : W → ℕ} {i j k l : ℕ}
    (a : Span q n i j) (b : Span p n k l) (hn : Rich n)
    (lo : i ≤ k) (mi : j ≤ k) (hi : j ≤ l) :
    Span (Sum.elim q p) n i l := by
  have sep (x y) : q x < p y := ((a.le x).2.trans (hn.pow mi)).trans_lt (b.le y).1
  constructor
  · rintro (x|x) (y|y) he
    · exact congrArg Sum.inl (a.inj he)
    · exact ((sep x y).ne he).elim
    · exact ((sep y x).ne he.symm).elim
    · exact congrArg Sum.inr (b.inj he)
  · rintro (x|y)
    · exact a.prime _
    · exact b.prime _
  · rintro (x|y)
    · exact ⟨(a.le x).1,(a.le x).2.trans (hn.pow hi)⟩
    · exact ⟨(hn.pow lo).trans_lt (b.le y).1,(b.le y).2⟩

abbrev Stages (J I K L : Type) := ((Option J ⊕ Option K) ⊕ Bool) ⊕ ((J × I) ⊕ (K × L))

def stage : Full J I K L → Stages J I K L
  | .inl (.inl none) => .inl (.inl (.inl none))
  | .inl (.inl (some (.inl j))) => .inl (.inl (.inl (some j)))
  | .inl (.inl (some (.inr u))) => .inr (.inl u)
  | .inl (.inr none) => .inl (.inl (.inr none))
  | .inl (.inr (some (.inl k))) => .inl (.inl (.inr (some k)))
  | .inl (.inr (some (.inr v))) => .inr (.inr v)
  | .inr b => .inl (.inr b)

omit [Fintype J] [Fintype K] [Fintype I] [Fintype L] in
theorem stage_inj : Function.Injective (stage (J:=J) (I:=I) (K:=K) (L:=L)) := by
  rintro (((_|(j|u))|(_|(k|v)))|b) (((_|(j'|u'))|(_|(k'|v')))|b') he <;>
    simp [stage] at he ⊢ <;> assumption

namespace Layout
variable (F : Layout n J I K L)

def select (i) := (F.sel i).val
def extra (i) := (F.ext i).val
def west (d : J × I → ℕ) : Group J I :=
  ⟨F.select (.inl none), fun j => F.select (.inl (some j)), F.a.u,d⟩
def east (d : K × L → ℕ) : Group K L :=
  ⟨F.select (.inr none), fun k => F.select (.inr (some k)), F.b.u,d⟩

theorem sel_span : Span F.select n 40 41 :=
  single (Subtype.val_injective.comp F.sel.injective) fun i => (F.sel i).property

theorem ext_span : Span F.extra n 51 52 :=
  single (Subtype.val_injective.comp F.ext.injective) fun i => (F.ext i).property

def labels : Stages J I K L → ℕ :=
  Sum.elim (Sum.elim F.select F.extra) (Sum.elim F.a.u F.b.u)

theorem aligned (hn : Rich n) : Span F.labels n 40 73 :=
  (F.sel_span.concat F.ext_span hn (by decide) (by decide) (by decide)).concat
    ((single F.a.inj F.a.range).concat (single F.b.inj F.b.range) hn
      (by decide) (by decide) (by decide)) hn (by decide) (by decide) (by decide)

variable [DecidableEq J] [DecidableEq I] [DecidableEq K] [DecidableEq L]

def final (d : J × I → ℕ) (e : K × L → ℕ) (δ : ℕ) : Plan (Full J I K L) (Roles J I K L) :=
  (F.west d).adjusted (F.east e) (F.extra true) (F.extra false) δ

theorem distinct (hn : Rich n) (d : J × I → ℕ) (e : K × L → ℕ) (δ : ℕ) :
    Distinct (F.final d e δ).size (n^39) := by
  have eq : (F.final d e δ).size = F.labels ∘ stage := by
    funext x
    rcases x with (((_|(j|u))|(_|(k|v)))|(_|_)) <;> rfl
  rw [eq]
  have sp := F.aligned hn
  exact ⟨fun i => sp.prime _,fun i => (hn.pow (by decide : 39 ≤ 40)).trans_lt
    (sp.le _).1,sp.inj.comp stage_inj⟩

end Layout
end
end Erdos1189.Supply
