import Erdos1189.FibreValues
/-! A vanishing polynomial at ground level is a boundary. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}


def Vanishing (a : Z → ℕ → K) (k : ℕ) (U : Finset ℕ) (x : Chain K Z) :=
  ∀ S t, Fits a k U S t → Span.test S t x = 0

def Ghost (a : Z → ℕ → K) (k : ℕ) (u : List ℕ) (x : Chain K Z) :=
  Live a k u x ∧ atGround x ∧ Vanishing a k u.toFinset x

theorem Ghost.move {c : K} (r : Ghost a k u x) (m : i ∈ u)
    (n : ¬ Made a k u (factor k i c x)) : Ghost a k u (factor k i c x) := by
  refine ⟨⟨r.1.1.act (List.mem_toFinset.mpr m) _,by rw [delta_factor,r.1.2.1,map_zero],n⟩,
    ?_,fun S t q => ?_⟩
  · rw [atGround,factor_apply,map_sub,ground_bump,map_smul,r.2.1]
  rw [factor_apply,map_sub,map_smul,test_bump q.size.le,r.2.2 _ _ q,mul_zero,smul_zero,sub_zero]

theorem ghost_step (r : Ghost a k u x) (z : Z) (sub : ∀ i ∈ v, i ∈ u)
    (q : Made a k u (product a k z v x)) :
    ∃ y, Ghost a k u y ∧ Represents a k u y z ∧
      ∀ w, Represents a k u x w → Represents a k u y w := by
  induction v generalizing x with
  | nil => exact (r.1.2.2 q).elim
  | cons i v ih =>
    have m : i ∈ u := sub i (List.mem_cons_self ..)
    by_cases h : Made a k u (factor k i (a z i) x)
    · exact ⟨x,r,⟨_,m,h⟩,fun _ e => e⟩
    have e : Ghost a k u (factor k i (a z i) x) :=
      r.move m h
    rw [product_cons,factor_product] at q
    obtain ⟨y,f,g,t⟩ := ih e (fun j b => sub j (List.mem_cons_of_mem _ b)) q
    exact ⟨y,f,g,fun w u => t w (u.retain m _)⟩

theorem Ghost.all (r : Ghost a k u x) (T : Finset Z) :
    ∃ y, Ghost a k u y ∧ ∀ z ∈ T, Represents a k u y z := by
  induction T using Finset.induction_on with
  | empty => exact ⟨x,r,by simp⟩
  | @insert z T _ ih =>
    obtain ⟨y,f,g⟩ := ih
    obtain ⟨w,p,q,h⟩ := ghost_step f z (fun _ m => m) (f.1.by_product z)
    refine ⟨w,p,fun t m => ?_⟩
    rcases mem_insert.mp m with rfl|e
    · exact q
    · exact h t (g t e)


theorem contradiction_at [Nonempty Z] (p : First a k u.toFinset) (code : ∀ z i, a z i ≠ 0)
    (d : u.Nodup) (r : Ghost a k u x) (g : ∀ z, Represents a k u x z) : False := by
  obtain ⟨S,t,q,e⟩ := select p code r.1 g
  obtain ⟨h,c⟩ := singles p q
  have v : Legal u.toFinset k (peak a k u S h) := face_valid q _
  have f : ground (peak a k u S h) = peak a k u S h := face_ground ..
  have t1 := carries e q r.1.1 v
  have t2 := carries (peak_eigen q c) q v r.1.1
  have b := times_ground (k:=k) (peak a k u S h) x
  rw [f,r.2.1] at b
  rw [b,r.2.2 _ _ q,zero_smul,sub_zero] at t2
  have y := t2.sub t1
  rw [sub_sub_cancel] at y
  exact r.1.2.2 (y.cancel (peak_ne code d q c))

theorem radical [Fintype Z] [Nonempty Z] (p : First a k u.toFinset)
    (code : ∀ z i, a z i ≠ 0) (d : u.Nodup) (v : Legal u.toFinset k x)
    (g : atGround x) (n : Vanishing a k u.toFinset x) : Made a k u x := by
  by_contra f
  have r : Ghost a k u x := ⟨⟨v,closed g,f⟩,g,n⟩
  obtain ⟨_,h,t⟩ := r.all univ
  exact contradiction_at p code d h (fun z => t z (mem_univ _))

end
end Erdos1189.Fibre
