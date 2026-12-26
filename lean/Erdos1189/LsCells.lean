import Erdos1189.LsCode

/-! A permutation of any positive common period may send every
residue class to some class in the collection. Class sizes then force
the labels, so its lift is an action in the sense used above. -/
namespace Erdos1189.Sieved.Meter.Symmetry
open Finset Grid Fixed
open scoped Classical
noncomputable section

def cell (N d r : ℕ) := (range N).filter (fun x => x % d = r)

variable {D : Mask} {d N r : ℕ} {a b : Grid.Choice} {f : ℕ → ℕ}

theorem cell_card (v : d ∣ N) (t : r < d) :
    (cell N d r).card = N/d := by
  have p := (Nat.zero_le r).trans_lt t
  refine Eq.trans ?_ (card_range (N/d))
  refine card_bij (fun i _ => i/d) ?_ ?_ ?_
  · intro i m
    rw [mem_range,Nat.div_lt_iff_lt_mul p,Nat.div_mul_cancel v]
    exact mem_range.mp (mem_filter.mp m).1
  · intro i h j u eq
    have q := Nat.mod_add_div i d
    rwa [(mem_filter.mp h).2,eq,←(mem_filter.mp u).2,Nat.mod_add_div,eq_comm] at q
  · intro i m
    have b : d*(i+1) ≤ N := (Nat.mul_le_mul_left d (mem_range.mp m)).trans_eq
      (Nat.mul_div_cancel' v)
    have l := Nat.add_lt_add_left t (d*i)
    have hi : r + d*i < N := by rw [Nat.mul_succ] at b; omega
    refine ⟨r+d*i,mem_filter.mpr ⟨mem_range.mpr hi,?_⟩,?_⟩
    · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t]
    rw [Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt t,zero_add]

def Incidence (D : Mask) (N : ℕ) (f : ℕ → ℕ) : Prop :=
  0 < N ∧ (∀ d ∈ D, d ∣ N) ∧ Set.InjOn f ↑(range N) ∧
  ∀ d ∈ D, ∀ r < d, ∃ e ∈ D, ∃ s < e, (cell N d r).image f = cell N e s

theorem label_forced (p : Incidence D N f) (h : d ∈ D) (t : r < d) :
    ∃ s < d, (cell N d r).image f = cell N d s := by
  obtain ⟨l,m,i,u⟩ := p
  obtain ⟨e,g,s,a,w⟩ := u d h r t
  have b := congrArg Finset.card w
  rw [card_image_of_injOn (i.mono (show (↑(cell N d r): Set ℕ) ⊆ ↑(range N)
    from fun _ z => (mem_filter.mp z).1)),cell_card (m d h) t,cell_card (m e g) a] at b
  have j := Nat.div_pos (Nat.le_of_dvd l (m d h)) ((Nat.zero_le r).trans_lt t)
  have ne : N/d*d = N/d*e :=
    (Nat.div_mul_cancel (m d h)).trans (by rw [b,Nat.div_mul_cancel (m e g)])
  have z := Nat.eq_of_mul_eq_mul_left j ne
  subst e
  exact ⟨s,a,w⟩

theorem incidence_action (p : Incidence D N f) :
    Action D (fun x => f (x % N)) := by
  intro d h x y a
  obtain ⟨s,_,e⟩ := label_forced p h (Nat.mod_lt x
    (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero p.1.ne' (p.2.1 d h))))
  have u (z) (w : z ≡ x [MOD d]) : f (z % N) % d = s := by
    have t : z % N ∈ cell N d (x%d) :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ p.1),
        (Nat.mod_mod_of_dvd _ (p.2.1 d h)).trans w⟩
    have m := mem_image_of_mem f t
    rw [e] at m
    exact (mem_filter.mp m).2
  exact (u x (Nat.ModEq.refl _)).trans (u y a.symm).symm

def Related (D : Mask) (a b : Grid.Choice) : Prop :=
  ∃ (N : ℕ) (f : ℕ → ℕ), Incidence D N f ∧
    ∀ d ∈ D, (cell N d (a d % d)).image f = cell N d (b d % d)

theorem related_moves (h : Related D a b) : Moves D a b := by
  obtain ⟨N,f,p,t⟩ := h
  refine ⟨_,incidence_action p,fun d m => ?_⟩
  have u : a d % N ∈ cell N d (a d % d) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ p.1),Nat.mod_mod_of_dvd _ (p.2.1 d m)⟩
  have g := mem_image_of_mem f u
  rw [t d m] at g
  exact (mem_filter.mp g).2

end
end Erdos1189.Sieved.Meter.Symmetry
