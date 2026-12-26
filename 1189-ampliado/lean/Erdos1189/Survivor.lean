import Erdos1189.GoodChains
/-! If a cycle survives, each challenge can be assigned a scalar
on the same surviving class. No field extension is needed. -/
namespace Erdos1189.Span
noncomputable section
open Finset
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}

def Live (a : Z → ℕ → K) (k : ℕ) (u : List ℕ) (x : Chain K Z) :=
  Legal u.toFinset k x ∧ delta a k u x = 0 ∧ ¬Made a k u x

def Represents (a : Z → ℕ → K) (k : ℕ) (u : List ℕ) (x : Chain K Z) (z : Z) :=
  ∃ i ∈ u, Made a k u (factor k i (a z i) x)

theorem Live.by_product (v : Live a k u x) (z : Z) :
    Made a k u (product a k z u x) :=
  ⟨_,v.1.tagged z,by rw [delta_tag,v.2.1,map_zero,sub_zero]⟩

theorem Represents.retain (p : Represents a k u x z) (m : i ∈ u) (t : K) :
    Represents a k u (factor k i t x) z := by
  obtain ⟨j,h,g⟩ := p
  exact ⟨j,h,by rw [factors]; exact g.move m t⟩

theorem select_factor (r : Live a k u x) (z : Z) (sub : ∀ i ∈ v, i ∈ u)
    (q : Made a k u (product a k z v x)) :
    ∃ y, Live a k u y ∧ Represents a k u y z ∧
      ∀ w, Represents a k u x w → Represents a k u y w := by
  induction v generalizing x with
  | nil => exact (r.2.2 q).elim
  | cons i v ih =>
    have m : i ∈ u := sub i (List.mem_cons_self ..)
    by_cases h : Made a k u (factor k i (a z i) x)
    · exact ⟨x,r,⟨_,m,h⟩,fun _ e => e⟩
    have e : Live a k u (factor k i (a z i) x) :=
      ⟨r.1.act (List.mem_toFinset.mpr m) _,by rw [delta_factor,r.2.1,map_zero],h⟩
    rw [product_cons,factor_product] at q
    obtain ⟨y,f,g,t⟩ := ih e (fun j b => sub j (List.mem_cons_of_mem _ b)) q
    exact ⟨y,f,g,fun w u => t w (u.retain m _)⟩

theorem Live.all (r : Live a k u x) (T : Finset Z) :
    ∃ y, Live a k u y ∧ ∀ z ∈ T, Represents a k u y z := by
  induction T using Finset.induction_on with
  | empty => exact ⟨x,r,by simp⟩
  | @insert z T _ ih =>
    obtain ⟨y,f,g⟩ := ih
    obtain ⟨w,p,q,h⟩ := select_factor f z (fun _ m => m) (f.by_product z)
    refine ⟨w,p,fun t m => ?_⟩
    rcases mem_insert.mp m with rfl|e
    · exact q
    · exact h t (g t e)

theorem Live.unique (r : Live a k u x) {s t : K}
    (l : Made a k u (factor k d s x)) (h : Made a k u (factor k d t x)) :
    t = s := by
  by_contra v
  apply r.2.2
  have p := l.sub h
  rw [factor_apply,factor_apply,sub_sub_sub_cancel_left,← sub_smul] at p
  exact p.cancel (sub_ne_zero.mpr v)

theorem Live.weight (r : Live a k u x) (q : T ⊆ u.toFinset)
    (f : ∀ d ∈ T, ∃ t : K, t ≠ 0 ∧ Made a k u (factor k d t x)) :
    ∃ c : Index, c.support = T ∧ ¬Made a k u (bump k c x) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0,Finsupp.support_zero,by rw [r.1.plain]; exact r.2.2⟩
  | @insert d T _ ih =>
    have s := (insert_subset_iff.mp q).2
    obtain ⟨b,h,g⟩ := ih s (fun i a => f i (mem_insert_of_mem a))
    obtain ⟨t,t0,e⟩ := f d (mem_insert_self _ _)
    refine ⟨step d 1 + b,by rw [plus_support,step_support Nat.one_pos,h,singleton_union],?_⟩
    intro w
    have v := e.lift (b:=b) (h.symm ▸ s)
    rw [factor_apply,map_sub,bump_add,map_smul] at v
    have z := w.sub v
    rw [sub_sub_cancel] at z
    exact g (z.cancel t0)

theorem Live.rank (r : Live a k u x) (q : T ⊆ u.toFinset)
    (f : ∀ d ∈ T, ∃ t : K, t ≠ 0 ∧ Made a k u (factor k d t x)) : T.card ≤ k := by
  obtain ⟨b,rfl,h⟩ := r.weight q f
  by_contra! p
  apply h
  rw [bump_zero p]
  exact Made.nil ..


def Hittable (a : Z → ℕ → K) (k : ℕ) (U : Finset ℕ) :=
  ∃ S ⊆ U, S.card ≤ k ∧ ∃ t : ℕ → K, ∀ z, ∃ d ∈ S, t d = a z d

omit [Field K] in
theorem Hittable.enlarge (h : Hittable a k S) (s : S ⊆ U) (t : k ≤ m) : Hittable a m U := by
  obtain ⟨B,l,b,g⟩ := h
  exact ⟨B,l.trans s,b.trans t,g⟩

theorem Live.cover [Fintype Z] (r : Live a k u x) (p : ∀ z i, a z i ≠ 0) :
    Hittable a k u.toFinset := by
  obtain ⟨y,h,g⟩ := r.all univ
  let S := u.toFinset.filter fun i => ∃ t : K, t ≠ 0 ∧ Made a k u (factor k i t y)
  have f : ∀ i ∈ S, ∃ t : K, t ≠ 0 ∧ Made a k u (factor k i t y) :=
    fun _ m => (mem_filter.mp m).2
  have v := h.rank (filter_subset _ _) f
  choose t ht using f
  refine ⟨S,filter_subset _ _,v,fun i => if m : i ∈ S then t i m else 0,fun z => ?_⟩
  obtain ⟨d,m,e⟩ := g z (mem_univ _)
  have q : d ∈ S := mem_filter.mpr ⟨List.mem_toFinset.mpr m,_,p z d,e⟩
  exact ⟨d,q,by simpa only [dite_eq_left q] using h.unique e (ht d q).2⟩

theorem unbounded [Fintype Z] (p : ∀ z i, a z i ≠ 0) (n : ¬ Hittable a k u.toFinset)
    (h : Legal u.toFinset k x) (f : delta a k u x = 0) : Made a k u x := by
  by_contra v
  exact n (Live.cover ⟨h,f,v⟩ p)

end
end Erdos1189.Span
