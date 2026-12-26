import Erdos1189.Tight
import Erdos1189.Resolve
/-! Divisibility matchings read from the side of the available labels.
Avoid keeping partial matching maps in a partition. -/
namespace Erdos1189.Transport.Tiling
open Finset Grid Direct
variable {A B C D G M R U T S H V Y J K : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

def away (T B : Mask) := B.filter fun d => ∀ g ∈ T, ¬ d ∣ g

def Fits (G B : Mask) := ∀ T ∈ G.powerset, (away T B).card + T.card ≤ G.card
instance (G B) : Decidable (Fits G B) := by
  unfold Fits
  infer_instance

theorem mem_away : d ∈ away T B ↔ d ∈ B ∧ ∀ g ∈ T, ¬ d ∣ g := mem_filter

theorem away_mono (z : S ⊆ T) (s : A ⊆ B) : away T A ⊆ away S B := by
  intro d m
  obtain ⟨e,h⟩ := mem_away.mp m
  exact mem_away.mpr ⟨s e,fun _ i => h _ (z i)⟩

theorem away_split (T B : Mask) : (away T B).card + (lower T B).card = B.card := by
  have t : away T B = B \ lower T B := by
    ext d
    simp only [mem_sdiff,mem_lower,mem_away]
    constructor
    · exact fun ⟨a,z⟩ => ⟨a,fun ⟨_,i,l,e⟩ => z _ l e⟩
    · exact fun ⟨a,z⟩ => ⟨a,fun i l e => z ⟨a,i,l,e⟩⟩
  rw [t]
  exact card_sdiff_add_card_eq_card (filter_subset _ _)

theorem Fits.sub (h : Fits G B) (t : A ⊆ B) : Fits G A :=
  fun T e => (Nat.add_le_add_right (card_le_card (away_mono Subset.rfl t)) _).trans (h T e)

theorem Fits.card (h : Fits G B) : B.card ≤ G.card := by
  have e : away ∅ B = B := by ext; simp [mem_away]
  simpa only [e,card_empty,Nat.add_zero] using h ∅ (mem_powerset.mpr (empty_subset _))

theorem Fits.inside (h : Fits G B) (s : B ⊆ D) : B ⊆ lower G D := by
  have t := h G (mem_powerset.mpr Subset.rfl)
  have e := away_split G B
  have u := eq_of_subset_of_card_le (show lower G B ⊆ B from filter_subset _ _) (by omega)
  have l := lower_mono (S:=G) Subset.rfl s
  rwa [u] at l

theorem full_iff (e : B.card = G.card) : Fits G B ↔ Leads G B := by
  constructor <;> intro f T m <;> have v := f T m <;> have y := away_split T B <;> omega

theorem fits_nil (G : Mask) : Fits G ∅ := by
  intro T t
  simpa only [away,filter_empty,card_empty,zero_add] using card_le_card (mem_powerset.mp t)


def Bound (G B T : Mask) := T ⊆ G ∧ (away T B).card + T.card = G.card

theorem Bound.meet (h : Fits G B) (u : Bound G B S) (v : Bound G B T) :
    Bound G B (S ∩ T) := by
  have si : S ∩ T ⊆ G := inter_subset_left.trans u.1
  have su := union_subset u.1 v.1
  have f : away S B ∪ away T B ⊆ away (S ∩ T) B :=
    union_subset (away_mono inter_subset_left Subset.rfl) (away_mono inter_subset_right Subset.rfl)
  have e : away S B ∩ away T B = away (S ∪ T) B := by
    ext d
    simp only [mem_inter,mem_away,mem_union]
    constructor
    · exact fun ⟨⟨b,w⟩,_,p⟩ => ⟨b,fun i z => z.elim (w i) (p i)⟩
    · exact fun ⟨b,w⟩ => ⟨⟨b,fun i z => w i (.inl z)⟩,b,fun i z => w i (.inr z)⟩
  have a := card_union_add_card_inter (away S B) (away T B)
  rw [e] at a
  have l := card_le_card f
  have t := card_union_add_card_inter S T
  have y := h _ (mem_powerset.mpr su)
  have r := h _ (mem_powerset.mpr si)
  exact ⟨si,by have := u.2; have := v.2; omega⟩

theorem stuck_one (h : Fits G B) (e : ¬Fits G (insert d B)) :
    ∃ T, Bound G B T ∧ ∀ g ∈ T, ¬ d ∣ g := by
  unfold Fits at e
  push Not at e
  obtain ⟨T,m,l⟩ := e
  have y := h T m
  rw [away,filter_insert] at l
  split at l
  next b =>
    have u : (insert d (away T B)).card ≤ (away T B).card + 1 := card_insert_le _ _
    change G.card < (insert d (away T B)).card + T.card at l
    exact ⟨T,⟨mem_powerset.mp m,by omega⟩,b⟩
  · exact (l.not_ge y).elim

theorem stuck_many (h : Fits G B) (e : ∀ d ∈ R, ¬Fits G (insert d B)) :
    ∃ T, Bound G B T ∧ ∀ d ∈ R, ∀ g ∈ T, ¬ d ∣ g := by
  induction R using Finset.induction_on with
  | empty =>
    have y := h G (mem_powerset.mpr Subset.rfl)
    exact ⟨G,⟨Subset.rfl,by omega⟩,by simp⟩
  | @insert d R _ ih =>
    obtain ⟨S,u,f⟩ := stuck_one h (e _ (mem_insert_self _ _))
    obtain ⟨T,v,z⟩ := ih (fun i a => e _ (mem_insert_of_mem a))
    refine ⟨S ∩ T,u.meet h v,fun i m g t => ?_⟩
    rcases mem_insert.mp m with rfl|b
    · exact f g (mem_inter.mp t).1
    exact z i b g (mem_inter.mp t).2

theorem maximal_full (h : Fits G B) (s : B ⊆ A)
    (e : ∀ d ∈ A, d ∉ B → ¬Fits G (insert d B)) :
    Leads G A ↔ B.card = G.card := by
  refine ⟨fun l => ?_,fun u => ((full_iff u).mp h).trans (sub_leads s)⟩
  obtain ⟨T,w,z⟩ := stuck_many h (R:=A \ B)
    (fun d i => e _ (mem_sdiff.mp i).1 (mem_sdiff.mp i).2)
  have t : lower T A ⊆ lower T B := by
    intro d m
    obtain ⟨v,g,q,r⟩ := mem_lower.mp m
    have dB : d ∈ B := Classical.byContradiction fun y => z _ (mem_sdiff.mpr ⟨v,y⟩) g q r
    exact mem_lower.mpr ⟨dB,g,q,r⟩
  have i := (l _ (mem_powerset.mpr w.1)).trans (card_le_card t)
  have y := w.2
  have a := away_split T B
  exact h.card.antisymm (by omega)

end Erdos1189.Transport.Tiling
