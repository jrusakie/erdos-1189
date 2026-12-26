import Erdos1189.Normalize

/-! Shift and square. One product doubles the interval covered,
irrespective of the length or period. -/
namespace Erdos1189.Fusion
open Finset Grid Transport
variable {a b c : Atom} {A B C : Demand} {U : Mask} {d e r s t z j : ℕ} {F G : Family}

def move (t : ℕ) (a : Atom) : Atom := (a.1,(a.2+t) % a.1)
def undo (t : ℕ) (a : Atom) : Atom := move (a.1-t % a.1) a

theorem undo_ok (t : ℕ) (h : 0 < b.1) : (undo t b).2 + t ≡ b.2 [MOD b.1] := by
  have v := Nat.ModEq.add (Nat.mod_modEq (b.2+(b.1-t%b.1)) b.1) (Nat.mod_modEq t b.1).symm
  have eq : b.2 + (b.1-t%b.1) + t % b.1 = b.2 + b.1 := by
    rw [add_assoc,Nat.sub_add_cancel (Nat.mod_lt _ h).le]
  have w : b.2 + b.1 ≡ b.2 [MOD b.1] := by simp [Nat.ModEq]
  exact v.trans (eq.symm ▸ w)

theorem reindex {f : Atom → Atom} (h : Target U j A) (eq : ∀ a, (f a).1 = a.1)
    (hb : ∀ a, 0 < a.1 → (f a).2 < a.1) : Target U j (A.image f) := by
  refine ⟨?_,card_image_le.trans h.2.1,?_⟩
  · intro b m
    obtain ⟨a,p,rfl⟩ := mem_image.mp m
    rw [eq]
    obtain ⟨x,u⟩ := h.1 _ p
    exact ⟨x,hb a ((Nat.zero_le _).trans_lt u)⟩
  · intro a m b n e
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    obtain ⟨y,hy,rfl⟩ := mem_image.mp n
    rw [eq,eq] at e
    exact congrArg f (h.2.2 x hx y hy e)

def tail (t : ℕ) (A : Demand) := ∀ z < t, ∃ a ∈ A, z+t ≡ a.2 [MOD a.1]
def plus (t : ℕ) (F : Family) := F.image fun A => A.image (move t)

theorem shift_describes (h : Describes U j (Span t) F) :
    Describes U j (tail t) (plus t F) := by
  constructor
  · intro B m
    obtain ⟨A,p,rfl⟩ := mem_image.mp m
    obtain ⟨l,r⟩ := h.1 A p
    refine ⟨reindex l (fun _ => rfl) (fun _ v => Nat.mod_lt _ v),fun z w => ?_⟩
    obtain ⟨a,k,q⟩ := r z w
    exact ⟨move t a,mem_image_of_mem _ k,(q.add_right t).trans (Nat.mod_modEq _ _).symm⟩
  · intro B b u
    have pos (i) (m : i ∈ B) : 0 < i.1 := (Nat.zero_le _).trans_lt (b.1 _ m).2
    have pre : Target U j (B.image (undo t)) :=
      reindex b (fun _ => rfl) (fun _ v => Nat.mod_lt _ v)
    have p : Span t (B.image (undo t)) := by
      intro z w
      obtain ⟨i,m,e⟩ := u z w
      exact ⟨_,mem_image_of_mem _ m,Nat.ModEq.add_right_cancel' t
        (e.trans (undo_ok t (pos _ m)).symm)⟩
    obtain ⟨A,m,s⟩ := h.2 _ pre p
    refine ⟨A.image (move t),mem_image_of_mem _ m,fun c mc => ?_⟩
    obtain ⟨a,ma,rfl⟩ := mem_image.mp mc
    obtain ⟨i,mi,v⟩ := s a ma
    obtain ⟨o,w,rfl⟩ := mem_image.mp mi
    exact ⟨o,w,v.1,((Nat.mod_modEq (a.2+t) a.1).of_dvd v.1).trans
      ((v.2.add_right t).trans (undo_ok t (pos _ w)))⟩

theorem square (v : ∀ i ∈ U, 1 < i) (cl : ClosedBelow U) (h : Describes U j (Span t) F) :
    Describes U j (Span (t*2)) (Product j F (plus t F)) := by
  have e : Span (t*2) = fun D => Span t D ∧ tail t D := by
    funext D
    apply propext
    constructor
    · intro w
      exact ⟨fun z l => w z (by omega),fun z l => w (z+t) (by omega)⟩
    · rintro ⟨a,b⟩ z l
      by_cases m : z < t
      · exact a z m
      simpa only [Nat.sub_add_cancel (le_of_not_gt m)] using b (z-t) (by omega)
  rw [e]
  apply product_rule v cl (fun _ _ b => b.span) _ h (shift_describes h)
  intro A B b a z w
  obtain ⟨i,m,l⟩ := a z w
  obtain ⟨o,p,g⟩ := b i m
  exact ⟨_,p,(l.of_dvd g.1).trans g.2⟩

end Erdos1189.Fusion
