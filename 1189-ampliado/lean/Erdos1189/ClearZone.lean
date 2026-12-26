import Erdos1189.FlowMarks
/-! Stream the charged query and the two local tests.
Self-reduction gives exactly the same preferred witness. -/
namespace Erdos1189.Grid.Stream
open Finset Fusion
variable {A B P Q L R : Demand} {a b : Atom} {c : Price} {k x n K E i m : ℕ}
    {W H U V S D : Mask} {j : Cut} {f : Need}

def emptyOnly : Need := fun _ H => H = ∅
instance (i H) : Decidable (emptyOnly i H) := by unfold emptyOnly; infer_instance

theorem down_empty : Down emptyOnly := by
  intro i m _ H W v z
  exact subset_empty.mp (v.trans (le_of_eq z))

theorem missing_eq (W S : Mask) (r : Choice) :
    missing W (assemble S r) = W \ paint W S r := by
  ext z
  constructor
  · intro l
    obtain ⟨m,e⟩ := mem_missing.mp l
    refine mem_sdiff.mpr ⟨m,fun h => ?_⟩
    obtain ⟨d,v,t⟩ := (mem_paint.mp h).2
    exact e (d,r d) (mem_image_of_mem _ v) t
  · intro l
    obtain ⟨m,e⟩ := mem_sdiff.mp l
    refine mem_missing.mpr ⟨m,fun a v t => ?_⟩
    obtain ⟨d,y,rfl⟩ := mem_image.mp v
    exact e (mem_paint.mpr ⟨m,d,y,t⟩)

theorem solved {r : Choice} :
    emptyOnly i (missing W (assemble S r)) ↔ Solves W S r := by
  rw [emptyOnly,missing_eq,sdiff_eq_empty_iff_subset]
  exact ⟨fun h z m => (mem_paint.mp (h m)).2,
    fun h _ m => mem_paint.mpr ⟨m,h _ m⟩⟩

theorem empty_iff :
    feasible emptyOnly W U c K E = true ↔ Scalar.filled W U c K E := by
  rw [feasible_choices down_empty,Scalar.filled_iff]
  simp only [Finset.Nonempty,mem_finish,solved]
  exact exists_congr fun S => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun r => and_congr_right fun _ => and_comm

def test (H U : Mask) (k : ℕ) := feasible emptyOnly H U zero k 0 = true
instance (H U k) : Decidable (test H U k) := by unfold test; infer_instance

theorem test_eq : test H U k = Scalar.localTest H U k := propext empty_iff

theorem trim_same {Q R : Mask → Prop} [DecidablePred Q] [DecidablePred R]
    (e : ∀ D, Q D = R D) (l : List ℕ) (U : Mask) :
    Scalar.trim Q l U = Scalar.trim R l U := by
  induction l generalizing U with
  | nil => rfl
  | cons d l ih =>
    rw [Scalar.trim,Scalar.trim]
    split <;> rename_i z <;> rw [e] at z
    · rw [ite_eq_left z,ih]
    · rw [ite_eq_right z,ih]

theorem one_same {Q R : Mask → Prop} [DecidablePred Q] [DecidablePred R]
    (e : ∀ D, Q D = R D) (U : Mask) :
    Scalar.one Q U = Scalar.one R U := trim_same e _ _

def both (H W U V : Mask) (i m : ℕ) :=
  Scalar.one (fun D => test H D i) U ∩ Scalar.one (fun D => test W D m) V

theorem both_eq : both H W U V i m = Scalar.clash H W U V i m := by
  unfold both Scalar.clash Scalar.locate
  rw [one_same (R:=fun D => Scalar.localTest H D i) (fun _ => test_eq),
    one_same (R:=fun D => Scalar.localTest W D m) (fun _ => test_eq)]


def fight (H W : Mask) (i m : ℕ) : ℕ → Mask → Mask → Bool
  | 0,_,_ => false
  | n+1,U,V =>
    if test H U i ∧ test W V m then
      if h : (both H W U V i m).Nonempty then
        let d := (both H W U V i m).min' h
        fight H W i m n (U.erase d) V || fight H W i m n U (V.erase d)
      else true
    else false

theorem fight_eq : fight H W i m n U V = (Scalar.contest H W i m n U V).2 := by
  induction n generalizing U V with
  | zero => rfl
  | succ n ih =>
    rw [fight,Scalar.contest]
    by_cases h : test H U i ∧ test W V m
    · rw [ite_eq_left h,ite_eq_left (show Scalar.localTest H U i ∧ Scalar.localTest W V m from
        by simpa only [test_eq] using h)]
      simp only [both_eq]
      split
      · simp only [ih]
      · rfl
    · rw [ite_eq_right h,ite_eq_right (show ¬(Scalar.localTest H U i ∧ Scalar.localTest W V m) from
        by simpa only [test_eq] using h)]

def team (H W U : Mask) (i m : ℕ) := fight H W i m (U.card+1) U U

theorem team_eq : team H W U i m = Scalar.duet H W U i m := fight_eq

def joinTest (U : Mask) (k K : ℕ) (j : Cut) : Need :=
  fun s H =>
    ∃ a ∈ range (K-s+1), ∃ b ∈ range (K-s+1), s+a+b ≤ k ∧
      team (rest H ∅ j true) (rest H ∅ j false) (inside U j) a b = true
instance (U k K j s H) : Decidable (joinTest U k K j s H) := by
  unfold joinTest
  infer_instance

theorem team_mono {H' W' : Mask} (s : H' ⊆ H) (t : W' ⊆ W)
    (l : team H W U i m = true) : team H' W' U i m = true := by
  rw [team_eq,Scalar.duet_iff] at l ⊢
  obtain ⟨A,u,B,v,h,b,⟨r,n,j⟩,⟨q,o,g⟩,p⟩ := l
  exact ⟨A,u,B,v,h,b,⟨r,n,fun _ a => j _ (s a)⟩,⟨q,o,fun _ a => g _ (t a)⟩,p⟩

theorem zone_mono (s : H ⊆ W) (v : Bool) : rest H ∅ j v ⊆ rest W ∅ j v :=
  filter_subset_filter _ s

theorem down_join (U k K j) : Down (joinTest U k K j) := by
  intro i m e H W s y
  obtain ⟨a,u,b,v,h,p⟩ := y
  rw [mem_range] at u v
  exact ⟨a,mem_range.mpr (by omega),b,mem_range.mpr (by omega),by omega,
    team_mono (zone_mono s true) (zone_mono s false) p⟩

end Erdos1189.Grid.Stream
