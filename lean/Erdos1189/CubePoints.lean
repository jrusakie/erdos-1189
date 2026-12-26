import Erdos1189.OrbitBasis
/-! Detect one vertex of a cube without generating the cube. -/
namespace Erdos1189.Phase
open Finset Erdos1189.Span
variable {K : Type} [Field K] {Z : Type} {ξ : K} {u v : List ℕ} {S T U : Finset ℕ}
    {L k m i j n r d z : ℕ} {b c : Index} {l : List Z} {x y w : Chain K Z}

variable {v₁ v₂ : ℚ} {P : Col}

theorem mem_shift :
    (c,v₁) ∈ shift k i P ↔ c.support.card ≤ k ∧ ∃ a : Index, (a,v₁) ∈ P ∧ c = a + step i 1 := by
  induction P with
  | nil => simp [shift]
  | cons p P ih =>
    rcases p with ⟨b,t⟩
    rw [shift]
    simp only [put_eq]
    split
    next h =>
      rw [List.mem_cons,ih]
      constructor
      · rintro (e|⟨a,f⟩)
        · cases e; exact ⟨h,_,List.mem_cons_self,rfl⟩
        obtain ⟨d,y,s⟩ := f
        exact ⟨a,d,List.mem_cons_of_mem _ y,s⟩
      · rintro ⟨q,d,m,e⟩
        rcases List.mem_cons.mp m with l|m
        · cases l; exact .inl (by rw [e])
        exact .inr ⟨q,d,m,e⟩
    next h =>
      rw [ih]
      exact and_congr_right fun q => ⟨fun ⟨d,m,e⟩ => ⟨d,List.mem_cons_of_mem _ m,e⟩,by
        rintro ⟨d,m,e⟩
        rcases List.mem_cons.mp m with l|m
        · cases l; exact (h (e ▸ q)).elim
        exact ⟨d,m,e⟩⟩

theorem nodup_shift (h : P.Nodup) : (shift k i P).Nodup := by
  induction P with
  | nil => simp [shift]
  | cons p P ih =>
    rcases p with ⟨b,t⟩
    obtain ⟨a,l⟩ := List.nodup_cons.mp h
    rw [shift]
    split
    · refine List.nodup_cons.mpr ⟨?_,ih l⟩
      intro m
      obtain ⟨_,d,t,e⟩ := mem_shift.mp m
      rw [put_eq] at e
      rw [add_right_cancel e] at a
      exact a t
    · exact ih l

def Face (u : List ℕ) (b c : Index) :=
  ∀ j, c j = b j ∨ j ∈ u ∧ c j = b j + 1

theorem face_cons (n : i ∉ u) :
    Face (i::u) b c ↔ Face u b c ∨ ∃ a, Face u b a ∧ c = a + step i 1 := by
  constructor
  · intro h
    by_cases q : c i = b i
    · refine .inl fun j => ?_
      rcases h j with v|⟨m,e⟩
      · exact .inl v
      rcases List.mem_cons.mp m with rfl|v
      · exact .inl q
      exact .inr ⟨v,e⟩
    · have t := ((h i).resolve_left q).2
      refine .inr ⟨c.update i (b i),fun j => ?_,?_⟩
      · rw [Finsupp.update_apply]
        by_cases s : j = i
        · subst j; simp
        rw [ite_eq_right s]
        exact (h j).imp id (fun e => ⟨(List.mem_cons.mp e.1).resolve_left s,e.2⟩)
      ext j
      rw [Finsupp.add_apply,Finsupp.update_apply]
      by_cases s : j = i
      · subst j; simp [t]
      rw [ite_eq_right s,step_off (Ne.symm s),add_zero]
  · rintro (h|⟨a,h,rfl⟩) j
    · exact (h j).imp id fun t => ⟨List.mem_cons_of_mem i t.1,t.2⟩
    rw [Finsupp.add_apply]
    by_cases s : i = j
    · subst j
      exact .inr ⟨List.mem_cons_self,by rw [step_at,(h i).resolve_right (fun k => n k.1)]⟩
    rw [step_off s,add_zero]
    exact (h j).imp id fun t => ⟨List.mem_cons_of_mem i t.1,t.2⟩

theorem vertex (f : u.Nodup) (h : b.support.card ≤ k) :
    (c,v₁) ∈ vertices k b u ↔ v₁ = 1 ∧ c.support.card ≤ k ∧ Face u b c := by
  induction u generalizing c with
  | nil =>
    simp only [vertices,List.mem_singleton,Prod.mk.injEq,Face,List.not_mem_nil,false_and,
      or_false]
    exact ⟨fun ⟨e,q⟩ => ⟨q,e ▸ h,e ▸ fun _ => rfl⟩,
      fun ⟨q,_,e⟩ => ⟨Finsupp.ext e,q⟩⟩
  | cons i u ih =>
    obtain ⟨n,l⟩ := List.nodup_cons.mp f
    rw [vertices,List.mem_append,mem_shift,face_cons n]
    constructor
    · rintro (⟨t,a,m,e⟩|m)
      · obtain ⟨q,_,s⟩ := (ih l).mp m
        exact ⟨q,t,.inr ⟨a,s,e⟩⟩
      obtain ⟨q,t,s⟩ := (ih l).mp m
      exact ⟨q,t,.inl s⟩
    · rintro ⟨q,t,s|⟨a,s,rfl⟩⟩
      · exact .inr ((ih l).mpr ⟨q,t,s⟩)
      rw [plus_support] at t
      have g := (card_le_card (subset_union_left (s₁:=a.support)
        (s₂:=(step i 1).support))).trans t
      exact .inl ⟨by rwa [plus_support],a,(ih l).mpr ⟨q,g,s⟩,rfl⟩

theorem distinct (f : u.Nodup) (h : b.support.card ≤ k) :
    (vertices k b u).Nodup := by
  induction u with
  | nil => simp [vertices]
  | cons i u ih =>
    obtain ⟨n,l⟩ := List.nodup_cons.mp f
    rw [vertices]
    refine List.nodup_append.mpr ⟨nodup_shift (ih l),ih l,?_⟩
    rintro ⟨c,t⟩ p d v rfl
    obtain ⟨_,a,m,e⟩ := mem_shift.mp p
    have q := ((vertex l h).mp m).2.2 i
    have s := ((vertex l h).mp v).2.2 i
    have w := q.resolve_right (fun k => n k.1)
    have y := s.resolve_right (fun k => n k.1)
    rw [e,Finsupp.add_apply,step_at,w] at y
    omega
end Erdos1189.Phase
