import Erdos1189.FibrePoints
/-! An eigenvalue in every direction, including zero on the unused rows. -/
namespace Erdos1189.Fibre
noncomputable section
open Finset Erdos1189.Span
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U D : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}
    {t s : ℕ → K} {h : ℕ → Z}


def Eigen (a : Z → ℕ → K) (k : ℕ) (u : List ℕ) (x : Chain K Z) (t : ℕ → K) :=
  ∀ i ∈ u, Made a k u (factor k i (t i) x)

theorem inactive (r : Live a k u x) (q : Fits a k u.toFinset S t)
    (e : ∀ i ∈ S, Made a k u (factor k i (t i) x)) :
    Eigen a k u x t := by
  intro i m
  by_cases n : i ∈ S
  · exact e i n
  rw [q.off i n,factor_apply,zero_smul,sub_zero]
  have z : (step i 1).support ⊆ u.toFinset := by
    rw [step_support Nat.one_pos]
    exact singleton_subset_iff.mpr (List.mem_toFinset.mpr m)
  by_contra v
  have g : Live a k u (bump k (step i 1) x) :=
    ⟨r.1.shift z,by rw [delta_bump,r.2.1,map_zero],v⟩
  obtain ⟨c,h,w⟩ := g.weight q.inside
    (fun j l => ⟨t j,q.on j l,by rw [←bump_factor]; exact (e _ l).lift z⟩)
  have f : k < (step i 1+c).support.card := by
    rw [plus_support,h,step_support Nat.one_pos,singleton_union,card_insert_of_notMem n,q.size]
    exact Nat.lt_succ_self _
  rw [bump_add,bump_zero f] at w
  exact w (Made.nil ..)

theorem select (p : First a k u.toFinset) (code : ∀ z i, a z i ≠ 0)
    (r : Live a k u x) (g : ∀ z, Represents a k u x z) :
    ∃ S t, Fits a k u.toFinset S t ∧ Eigen a k u x t := by
  let S := u.toFinset.filter fun i => ∃ c : K, c ≠ 0 ∧ Made a k u (factor k i c x)
  have f : ∀ i ∈ S, ∃ c : K, c ≠ 0 ∧ Made a k u (factor k i c x) :=
    fun _ m => (mem_filter.mp m).2
  have v := r.rank (filter_subset _ _) f
  choose t ht using f
  let b := fun i => if m : i ∈ S then t i m else 0
  have hits : Serves a S b := by
    intro z
    obtain ⟨d,m,e⟩ := g z
    have q : d ∈ S := mem_filter.mpr ⟨List.mem_toFinset.mpr m,_,code z d,e⟩
    exact ⟨d,q,by simpa only [b,dite_eq_left q] using r.unique e (ht d q).2⟩
  have fit : Fits a k u.toFinset S b :=
    ⟨filter_subset _ _,v.antisymm (p _ (filter_subset _ _) _ hits),
      fun i m => by simpa only [b,dite_eq_left m] using (ht i m).1,
      fun i n => by simp [b,n],hits⟩
  exact ⟨S,b,fit,inactive r fit (fun i m => by simpa only [b,dite_eq_left m] using (ht i m).2)⟩

end
end Erdos1189.Fibre
