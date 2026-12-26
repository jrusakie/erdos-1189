import Erdos1189.SignalModels
namespace Erdos1189.Indicator
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Row Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {L k m i j n r d p h x : ℕ} {u v : List ℕ} {S T U D A : Mask}
    {b c e : Index} {P : Collection} {a : ℚ} {w g : Index → ℚ}
open Tape
variable {F G : ℕ → Index → ℚ}
open Erdos1189.Register

/-! Universal existence. Realizations can be supplied by any method. -/

def planar (u : List ℕ) (r : ℕ) (w : Mask → Index → ℚ) : Device :=
  table (u.toFinset.powerset ×ˢ boxAt u r)
    (fun p => letter p.1 p.2) (fun p => w p.1 p.2)

def binary (u : List ℕ) (w : Mask → ℚ) : Readout :=
  table u.toFinset.powerset bits w

theorem planar_value (d : u.Nodup) (s : S ⊆ u.toFinset) (b : e ∈ boxAt u r)
    (w : Mask → Index → ℚ) : value (planar u r w) u S e = w S e := by
  refine table_score (u.toFinset.powerset ×ˢ boxAt u r)
    (fun p => letter p.1 p.2) (fun p => w p.1 p.2) u (S,e)
    (mem_product.mpr ⟨mem_powerset.mpr s,b⟩) ?_
  rintro ⟨T,f⟩ m h
  obtain ⟨x,y⟩ := mem_product.mp m
  exact Prod.ext (bits_inj s (mem_powerset.mp x) (fun i a => congrArg Prod.fst (h i a)))
    (ext_index ((mem_boxAt d).mp b).1 ((mem_boxAt d).mp y).1
      (fun i a => congrArg Prod.snd (h i a)))

theorem binary_value (s : S ⊆ u.toFinset) (w : Mask → ℚ) :
    score (binary u w) u (bits S) = w S :=
  table_score _ _ w u S (mem_powerset.mpr s) (fun _ m => bits_inj s (mem_powerset.mp m))

def package (u : List ℕ) (k r : ℕ)
    (F : Mask → ℕ → Index → ℚ) (w : Mask → Index → ℚ) (G : Mask → ℕ → Index → ℚ) : Bundle :=
  ⟨fun j => planar u (k+1) (fun S => F S j),planar u r w,
    fun j => planar u (r+1) (fun S => G S j)⟩

variable (F₀ G₀ : Mask → ℕ → Index → ℚ) (w₀ : Mask → Index → ℚ)

theorem package_signal (d : u.Nodup) (s : S ⊆ u.toFinset)
    (b : e ∈ boxAt u (k+1)) (r : ℕ) :
    signal S k (fun j => value ((package u k r F₀ w₀ G₀).yes j) u S) e =
    signal S k (F₀ S) e := by
  simp only [signal,package,planar_value d s b]

theorem package_due (d : u.Nodup) (s : S ⊆ u.toFinset) (t : e.support ⊆ u.toFinset)
    (r : ℕ) : amountDue r (value (planar u r w₀) u S) e = amountDue r (w₀ S) e := by
  rw [←due d t,←due d t]
  apply sum_congr rfl
  intro b m
  apply planar_value d s
  have y := mem_neighbors.mp ((back_iff d t).mp m)
  exact (mem_boxAt d).mpr ⟨(Finsupp.support_mono
    (show b ≤ e from fun i => (y i).2.1)).trans t,fun i => (y i).1⟩

theorem package_tests (d : u.Nodup)
    (h : ∀ S ⊆ u.toFinset, S.card ≤ k → checked u S k r (F₀ S) (w₀ S) (G₀ S)) :
    tests u k r (package u k r F₀ w₀ G₀) := by
  rw [tests_iff d]
  intro S s y
  obtain ⟨⟨p,q⟩,z⟩ := h S s y
  refine ⟨⟨fun j n e b t => ?_,fun b m => ?_⟩,fun j n e b t => ?_⟩
  · simpa only [package,planar_value d s b] using p j n e b t
  · refine (sum_congr rfl ?_).trans (q b m)
    exact fun e n => package_signal F₀ G₀ w₀ d s ((mem_after d m).mp n).1 r
  rw [package_signal F₀ G₀ w₀ d s (origin d _),debt]
  simpa only [package,package_due w₀ d s (t.trans s),planar_value d s b,debt] using z j n e b t

theorem exist_tests (d : u.Nodup) (v : ∀ i ∈ u.toFinset, 1 < i) (h : k ≤ r) :
    ∃ Z, tests u k r Z := by
  have g : ∀ S : Mask, ∃ F w G, S ⊆ u.toFinset → S.card ≤ k → checked u S k r F w G := by
    intro S
    by_cases q : S ⊆ u.toFinset ∧ S.card ≤ k
    · obtain ⟨f,w,g,m⟩ := complete d v q.1 q.2 h
      exact ⟨f,w,g,fun _ _ => m⟩
    exact ⟨0,0,0,fun s t => (q ⟨s,t⟩).elim⟩
  choose F w G c using g
  exact ⟨_,package_tests F G w d c⟩

end
end Erdos1189.Indicator
