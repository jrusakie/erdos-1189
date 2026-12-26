import Erdos1189.TapeSupply
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}

/-! Universal policies and the nonzero supports of the response. -/

variable {B : Mask → Prop} {R : QuotientTable k} {w q : Quote k}

theorem guaranteed (h : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup)
    (b : policy u.toFinset k B) :
    ∃ w q : Quote k, ∃ R, equations u (k+1) B w q R := by
  let a := throughHeight k (k+1) x
  have g : record k x (k+1) a.1 (weights a.2) :=
    ⟨true_positive (all_emissions k x),delivered k (k+1) x⟩
  exact ⟨_,complete h v d b g⟩

theorem universal (h : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup)
    (s : ∀ C, B C → C.card ≤ k) :
    policy u.toFinset k B ↔ ∃ r ≤ k+1, ∃ w q : Quote k, ∃ R, equations u r B w q R := by
  constructor
  · exact fun g => ⟨_,le_rfl,guaranteed h v d g⟩
  rintro ⟨r,_,w,q,R,a⟩ S t y g
  exact obeys h v d s a t y g

def visible (u : List ℕ) (r : ℕ) (B : Mask → Prop) (R : QuotientTable k) (S : Mask) :=
  ∃ e ∈ opts (power r) u, e.support ⊆ S ∧ response u B R e ≠ 0

theorem visible_iff (h : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup)
    (s : ∀ C, B C → C.card ≤ k) (a : equations u r B w q R) (S : Mask) :
    visible u r B R S ↔ ∃ T ⊆ S, T ⊆ u.toFinset ∧ T.card ≤ k ∧ IsCoveringSet T := by
  constructor
  · rintro ⟨e,m,l,n⟩
    obtain ⟨C,j,b,c⟩ := contributor d (fun i z => proper k x i (v ▸ List.mem_toFinset.mpr z)) s a.1 m n
    exact ⟨C,j.trans l,j.trans ((power_iff d).mp m).1,s C b,c⟩
  rintro ⟨T,g,b,t,e⟩
  obtain ⟨f,m,l,n⟩ := detects h v d a.2 b t e
  exact ⟨f,m,l.trans g,n⟩

theorem recover (h : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup)
    (s : ∀ C, B C → C.card ≤ k) (a : equations u r B w q R) :
    (visible u r B R S ∧ ∀ T, T ⊂ S → ¬visible u r B R T) ↔
      S ⊆ u.toFinset ∧ S.card ≤ k ∧ IsIrreducibleCoveringSet S := by
  simp only [visible_iff h v d s a]
  constructor
  · rintro ⟨⟨T,l,f,b,c⟩,q⟩
    have e : S ⊆ T := Classical.byContradiction fun z => q T ⟨l,z⟩ ⟨T,Subset.rfl,f,b,c⟩
    have y := Subset.antisymm e l
    subst T
    exact ⟨f,b,c,fun U t g => q U t ⟨U,Subset.rfl,t.1.trans f,(card_le_card t.1).trans b,g⟩⟩
  rintro ⟨t,b,g⟩
  refine ⟨⟨S,Subset.rfl,t,b,g.1⟩,?_⟩
  rintro T s ⟨W,l,_,_,c⟩
  exact g.2 W ⟨l.trans s.1,fun v => s.2 (v.trans l)⟩ c

end
end Erdos1189.Tape
