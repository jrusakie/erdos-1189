import Erdos1189.ProjectStep
/-! Kill the high degree without introducing an error at the other coordinates. -/
namespace Erdos1189.Span
noncomputable section
open Finset
open scoped Classical
variable {K : Type} [Field K] {Z : Type} {a : Z → ℕ → K} {u v : List ℕ} {S T U : Finset ℕ}
    {k m i j n r d : ℕ} {b c : Index} {z : Z} {l : List Z} {x y w : Chain K Z}

def ExactFor (a : Z → ℕ → K) (k : ℕ) (u : List ℕ) :=
  ∀ (T : Finset ℕ) (m : ℕ) (x : Chain K Z), T ⊆ u.toFinset → k ≤ m →
    Legal u.toFinset k x → delta a k u x = 0 →
    (∀ i ∈ T, Below i (m+1) x) →
    ∃ y, Legal u.toFinset k y ∧ delta a k u y = x ∧ ∀ i ∈ T, Below i m y

theorem lower_degree (e : i ∉ u) (f : u.Nodup) (t : T ⊆ u.toFinset)
    (ih : ExactFor a k u) (l : k ≤ m) (q : m < n)
    (p : Legal (insert i u.toFinset) (k+1) y)
    (g : delta a (k+1) (i::u) y = x)
    (r : ∀ j ∈ T, Below j (m+1) y) (b : Below i (n+1) y) (s : Below i (m+2) x) :
    ∃ w, Legal (insert i u.toFinset) (k+1) w ∧ delta a (k+1) (i::u) w = x ∧
      (∀ j ∈ T, Below j (m+1) w) ∧ Below i n w := by
  have v := p.take i (n+1)
  rw [erase_insert (by simpa using e)] at v
  have h : delta a k u (coeff k i (n+1) y) = 0 := by
    rw [←leading e b,g,s.lost (show m+2 < n+1+1 by omega)]
  obtain ⟨z,a1,a2,a3⟩ := ih T m _ t l v h (fun j hj => (r j hj).take k i (n+1))
  let L := bump (k+1) (step i n) z
  have i0 : i ∉ u.toFinset := by simpa using e
  have hl : Legal (insert i u.toFinset) (k+1) L ∧ Below i n L ∧ coeff k i n L = z :=
    reenter a1 i0 _
  let M := delta a (k+1) (i::u) L
  have hp : Legal (insert i u.toFinset) (k+1) M :=
    hl.1.boundary (fun _ q => by simpa using q) a
  have nd : (i::u).Nodup := List.nodup_cons.mpr ⟨e,f⟩
  have d : coeff k i (n+1) M = coeff k i (n+1) y := by
    unfold M
    rw [leading e hl.2.1,hl.2.2,a2]
  refine ⟨y-M,p.sub hp,?_,?_,?_⟩
  · rw [map_sub,g,square_zero,sub_zero]
  · intro j hj
    have ne : i ≠ j := fun u => i0 (u.symm ▸ t hj)
    have hL : Below j m L := by
      have u := (a3 j hj).shift (k+1) (step i n)
      rwa [step_off ne,add_zero] at u
    exact (r j hj).sub (hL.boundary nd _ _)
  · apply (p.sub hp).lower (b.sub (hl.2.1.boundary nd _ _))
    rw [map_sub,d,sub_self]

theorem reduce_degree (e : i ∉ u) (f : u.Nodup) (t : T ⊆ u.toFinset)
    (ih : ExactFor a k u) (l : k ≤ m) (s : Below i (m+2) x)
    (p : Legal (insert i u.toFinset) (k+1) y)
    (g : delta a (k+1) (i::u) y = x)
    (r : ∀ j ∈ T, Below j (m+1) y) :
    ∃ w, Legal (insert i u.toFinset) (k+1) w ∧ delta a (k+1) (i::u) w = x ∧
      (∀ j ∈ T, Below j (m+1) w) ∧ Below i (m+1) w := by
  obtain ⟨n,b⟩ := max_deg y i
  induction n generalizing y with
  | zero => exact ⟨y,p,g,r,b.mono (Nat.zero_le _)⟩
  | succ n ind =>
    by_cases v : m < n
    · obtain ⟨w,h1,h2,h3,h4⟩ := lower_degree e f t ih l v p g r b s
      exact ind h1 h2 h3 h4
    · exact ⟨y,p,g,r,b.mono (by omega)⟩

end
end Erdos1189.Span
