import Erdos1189.DcRows

/-! Local counting for the rearranged rows at a control. -/
namespace Erdos1189.Dense.Dc
open Finset
open scoped Classical
noncomputable section

def projected (L : Ink) (p : ℕ) : Scope := (L.map (fun x => x p)).toFinset
def spare (p : ℕ) (L : Ink) : Scope := range p \ projected L p
def atLetter (L : Ink) (q a : ℕ) : Ink := L.filter (fun y => y q = a)
def openAt (L : Ink) (q p a : ℕ) : Scope := spare p (atLetter L q a)

variable {α β : Type} {s : Finset α} {A B : Scope} {L K : Ink} {S : Scope}
    {x y : Word} {d p q a b n m : ℕ}

theorem projected_card (L : Ink) (p : ℕ) : (projected L p).card ≤ L.card := by
  simpa [projected] using Multiset.toFinset_card_le (L.map fun x => x p)

@[simp] theorem projected_mem : a ∈ projected L p ↔ ∃ y ∈ L, y p = a := by
  simp [projected]

theorem spare_card (p : ℕ) (L : Ink) : p ≤ (spare p L).card + L.card := by
  have h : (range p).card ≤ (spare p L).card + (projected L p).card :=
    card_le_card_sdiff_add_card
  rw [card_range] at h
  exact h.trans (Nat.add_le_add_left (projected_card L p) _)

theorem spare_mem : a ∈ spare p L ↔ a < p ∧ ∀ y ∈ L, y p ≠ a := by
  simp [spare]

theorem atLetter_card (L : Ink) (q a : ℕ) : (atLetter L q a).card ≤ L.card :=
  Multiset.card_le_card (Multiset.filter_le _ _)

@[simp] theorem atLetter_mem : y ∈ atLetter L q a ↔ y ∈ L ∧ y q = a :=
  Multiset.mem_filter

theorem atLetter_nil (h : a ∉ projected L q) : atLetter L q a = 0 := by
  simpa [atLetter,Multiset.filter_eq_nil] using h

theorem openAt_card (L : Ink) (q p a : ℕ) :
    p ≤ (openAt L q p a).card + (atLetter L q a).card := spare_card _ _

theorem openAt_min (L : Ink) (q p a : ℕ) :
    p ≤ (openAt L q p a).card + L.card :=
  (openAt_card L q p a).trans (Nat.add_le_add_left (atLetter_card L q a) _)

theorem openAt_lb (h : L.card ≤ p-d) (hd : d ≤ p) (q a : ℕ) :
    d ≤ (openAt L q p a).card := by
  have := openAt_min L q p a
  omega

theorem openAt_eq (h : L.card ≤ p-d) (hd : d ≤ p) (hc : (openAt L q p a).card = d) :
    L.card = p-d ∧ (atLetter L q a).card = p-d := by
  have := openAt_card L q p a
  have := atLetter_card L q a
  omega

theorem openAt_lt (h : b ∈ openAt L q p a) : b < p := (spare_mem.mp h).1

theorem openAt_free (h : a ∉ projected L q) : openAt L q p a = range p := by
  simp [openAt,atLetter_nil h,spare,projected]

theorem openAt_safe (h : x p ∈ openAt L q p (x q)) : EmptyAt {q,p} L x := by
  intro y hy r
  obtain ⟨eq,ep⟩ := match_pair.mp r
  exact (spare_mem.mp h).2 y (atLetter_mem.mpr ⟨hy, eq.symm⟩) ep.symm

theorem safe_of_absent (h : x q ∉ projected L q) : EmptyAt {q,p} L x := by
  intro y hy r
  exact h (projected_mem.mpr ⟨y,hy,(match_pair.mp r).1.symm⟩)

theorem safe_of_spare (h : x p ∈ spare p L) : EmptyAt {p} L x := by
  intro y hy r
  exact (spare_mem.mp h).2 _ hy (match_one.mp r).symm

theorem filter_exclusive {γ : Type} (L : Multiset γ) (r s : γ → Prop)
    [DecidablePred r] [DecidablePred s] (h : ∀ y, s y → ¬r y) :
    (L.filter r).card + (L.filter s).card ≤ L.card := by
  have e : L.filter s ≤ L.filter fun y => ¬r y :=
    Multiset.monotone_filter_right L h
  have he := Multiset.card_le_card e
  have eq := congrArg Multiset.card (Multiset.filter_add_not r L)
  rw [Multiset.card_add] at eq
  omega

theorem atLetter_exclusive (L : Ink) (q : ℕ) (h : a ≠ b) :
    (atLetter L q a).card + (atLetter L q b).card ≤ L.card :=
  filter_exclusive L _ _ fun _ hb ha => h (ha.symm.trans hb)

theorem full_at_unique (hd : 0 < d) (size : L.card ≤ d)
    (all : ∀ a ∈ A, (atLetter L q a).card = d) : A.card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  by_contra hn
  have := atLetter_exclusive L q hn
  rw [all _ ha, all _ hb] at this
  omega

theorem heavy_choice (L : Ink) (q : ℕ) :
    ∃ a : ℕ, ∀ b : ℕ, b ≠ a → 2 * (atLetter L q b).card ≤ L.card := by
  by_cases h : ∃ a : ℕ, L.card < 2 * (atLetter L q a).card
  · obtain ⟨a,ha⟩ := h
    refine ⟨a,fun b hb => ?_⟩
    have := atLetter_exclusive L q hb
    omega
  push Not at h
  exact ⟨0,fun b _ => h b⟩

theorem heavy_bound (L : Ink) (q p : ℕ) (hL : L.card ≤ p) :
    ∃ a : ℕ, ∀ b : ℕ, b ≠ a → p ≤ 2 * (openAt L q p b).card := by
  obtain ⟨a,ha⟩ := heavy_choice L q
  refine ⟨a,fun b hb => ?_⟩
  have := ha b hb
  have := openAt_card L q p b
  omega

theorem outside {U V : Finset α} (h : V.card < U.card) :
    ∃ a ∈ U, a ∉ V := by
  by_contra! e
  exact not_lt_of_ge (card_le_card e) h

theorem outside_image {U : Finset β} (f : α → β) (h : s.card < U.card) :
    ∃ b ∈ U, ∀ i ∈ s, b ≠ f i := by
  obtain ⟨b,hb,hb'⟩ := outside (lt_of_le_of_lt (card_image_le (f:=f) (s:=s)) h)
  exact ⟨b,hb,fun i hi he => hb' (mem_image.mpr ⟨i,hi,he.symm⟩)⟩

theorem outside_heavy (h : p ≤ 2*A.card) (k : 2*L.card < p) (q : ℕ) :
    ∃ a ∈ A, a ∉ projected L q := by
  have := projected_card L q
  exact outside (by omega)

theorem openAt_some (h : L.card < p) (q a : ℕ) : (openAt L q p a).Nonempty := by
  have := openAt_min L q p a
  exact card_pos.mp (by omega)

end
end Erdos1189.Dense.Dc
