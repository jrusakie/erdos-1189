import Erdos1189.KcEquality

namespace Erdos1189.Dense.Kc
open Finset Dc
open scoped Classical
noncomputable section

variable {s : ℕ} {b n p g n' g' : Word} {F G : ℕ → Links} {V R : Scope} {T : Links}

structure Common (s : ℕ) (b : Word) (F : ℕ → Links) (V : Scope) (n : Word) : Prop where
  many : 3 ≤ s
  legal : ∀ i ∈ range s, n i < b i
  vs : V.card = s
  fc : ∀ i ∈ range s, (bars F n i).card = s-1
  proj : ∀ i ∈ range s, F i = line (bars F n i) (n i)
  sub : ∀ i ∈ range s, bars F n i ⊆ V

theorem Common.unique {V' : Scope} (h : Common s b F V n)
    (j : Common s b F V' n') (i : ℕ) (hi : i ∈ range s) : n i = n' i := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (bars F n i).card by
    rw [h.fc i hi]; have := h.many; omega)
  have f := mem_bars.mp hz
  rw [j.proj i hi] at f
  exact (mem_line.mp f).2

theorem Probe.common (h : Probe s b F G V R T) (neg : Negative s b G n) :
    Common s b F V n := by
  obtain ⟨p,g,w⟩ := h.witness
  have r := h.sharp neg w
  exact ⟨h.many,fun i hi => (neg i hi).1,r.vs,r.fc,r.proj,r.sub⟩

theorem Probe.all_pos (h : Probe s b F G V R T) (neg : Negative s b G n)
    (i : ℕ) (hi : i ∈ range s) :
    (G i).card = b i - 1 ∧ (G i).image Prod.fst = (range (b i)).erase (n i)
    ∧ Set.InjOn (Prod.fst : ℕ × ℕ → ℕ) (G i) := by
  have sub : (range (b i)).erase (n i) ⊆ (G i).image Prod.fst := by
    intro u hu
    obtain ⟨ne,hu⟩ := mem_erase.mp hu
    by_contra miss
    let m : Word := fun j => if j = i then u else n j
    have nm : Negative s b G m := by
      intro j hj
      by_cases ji : j = i
      · subst j
        simp only [m,ite_true]
        exact ⟨mem_range.mp hu,fun x he => miss (mem_image.mpr ⟨(u,x),he,rfl⟩)⟩
      simpa only [m,ji,ite_false] using neg j hj
    exact ne (by simpa only [m,ite_true] using (h.common nm).unique (h.common neg) i hi)
  have lim := card_le_card sub
  rw [card_erase_of_mem (mem_range.mpr (neg i hi).1),card_range] at lim
  have pay := h.gcost i hi
  have c : ((G i).image Prod.fst).card ≤ (G i).card := card_image_le
  refine ⟨by omega,(eq_of_subset_of_card_le sub ?_).symm,card_image_iff.mp (by omega)⟩
  rw [card_erase_of_mem (mem_range.mpr (neg i hi).1),card_range]
  omega

theorem coincident_images (h : Set.InjOn g (range s))
    (land : ∀ i ∈ range s, g i ∈ R) (size : R.card = s)
    (i : ℕ) (hi : i ∈ range s) (other : ∀ j ∈ range s, j ≠ i → g' j = g j)
    (d : Set.InjOn g' (range s)) (e : g' i ∈ R) : g' i = g i := by
  have onto : (range s).image g = R := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injOn h,card_range,size])
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact land j hj
  rw [←onto] at e
  obtain ⟨j,hj,eq⟩ := mem_image.mp e
  by_cases ne : j = i
  · subst j; exact eq.symm
  exact False.elim (ne (d hj hi ((other j hj ne).trans eq)))

structure Forced (s : ℕ) (b : Word) (F G : ℕ → Links) (V R : Scope) (T : Links)
    (n g : Word) : Prop extends Common s b F V n where
  rs : R.card = s
  ts : T.card = s
  gc : ∀ i ∈ range s, (G i).card = b i - 1
  inj : Set.InjOn g (range s)
  value : ∀ i ∈ range s, ∀ u x, (u,x) ∈ G i → u ≠ n i ∧ x = g i

theorem Probe.force (h : Probe s b F G V R T) :
    ∃ n g, Forced s b F G V R T n g := by
  obtain ⟨n,neg⟩ := h.negative
  obtain ⟨p,g,w⟩ := h.witness
  have base := h.common neg
  have sharp := h.sharp neg w
  refine ⟨n,g,base,sharp.rs,sharp.ts,fun i hi => (h.all_pos neg i hi).1,sharp.inj,?_⟩
  intro i hi u x hx
  obtain ⟨_,im,inj⟩ := h.all_pos neg i hi
  have m : u ∈ (G i).image Prod.fst := mem_image.mpr ⟨(u,x),hx,rfl⟩
  rw [im] at m
  obtain ⟨ne,mu⟩ := mem_erase.mp m
  refine ⟨ne,?_⟩
  let q : Word := fun j => if j = i then u else p j
  let f : Word := fun j => if j = i then x else g j
  have alt : Witness s b F G q f := by
    intro j hj
    by_cases ji : j = i
    · subst j
      simp only [q,f,ite_true]
      refine ⟨mem_range.mp mu,?_,?_⟩
      · intro z hz
        rw [base.proj i hi] at hz
        exact ne (mem_line.mp hz).2
      intro y hy
      exact congrArg Prod.snd (inj hy hx rfl)
    simpa only [q,f,ji,ite_false] using w j hj
  have e := h.sharp neg alt
  have eq := coincident_images (g':=f) sharp.inj sharp.lands sharp.rs i hi
    (fun j _ ji => ite_eq_right ji) e.inj (e.lands i hi)
  simpa only [f,ite_true] using eq

end
end Erdos1189.Dense.Kc
