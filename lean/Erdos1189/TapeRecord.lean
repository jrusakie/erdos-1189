import Erdos1189.CrossAnswer
namespace Erdos1189.Tape
open Finset Erdos1189.Span Erdos1189.Phase Erdos1189.Grid Erdos1189.Sweep
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {L k m i j n r d p h x : ℕ}
    {u v : List ℕ} {S T U D A : Finset ℕ} {b c e z : Index} {P : Collection}
open Erdos1189.Register

/-! Universal functional identities force an uncompressed record
at the same depth. Thus shallow certificates have genuine limits. -/

variable {B : Mask → Prop} {R : QuotientTable k} {w q : Quote k}

theorem implies_record (h : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup)
    (s : ∀ C, B C → C.card ≤ k) (a : equations u r B w q R)
    (j : reports (stock k x) k P) : record k x r P w := by
  refine ⟨true_positive j,fun e m l => ?_⟩
  rw [←v] at m
  obtain ⟨t,z⟩ := (ledger_iff h v d).mp m
  have y := a.2 e t
  have o : response u B R e = 0 := by
    by_contra f
    obtain ⟨C,c,b,p⟩ := contributor d
      (fun i z => proper k x i (v ▸ List.mem_toFinset.mpr z)) s a.1 t f
    obtain ⟨T,g,n⟩ := reduce_to_irreducible p
    have u' := (g.trans c).trans (entry_iff.mp m).1.1
    rw [v] at u'
    exact l _ ((j _).mpr ⟨u',(card_le_card g).trans (s _ b),n⟩) (g.trans c)
  rwa [o,z,zero_mul,add_zero,add_zero] at y

theorem at_depth (h : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup)
    (s : ∀ C, B C → C.card ≤ k) (j : reports (stock k x) k P) :
    (∃ q R, equations u r B w q R) ↔ policy u.toFinset k B ∧ record k x r P w := by
  refine ⟨?_,fun a => complete h v d a.1 a.2⟩
  rintro ⟨q,R,a⟩
  exact ⟨fun _ => obeys h v d s a,implies_record h v d s a j⟩

theorem depth_needed (h : 1 ≤ k) (v : u.toFinset = stock k x) (d : u.Nodup)
    {W Q : Plain k} {M : Decorated k} (a : inspect u r x A W Q M) :
    Nat.log 2 k / 8 ≤ r := by
  have p := accept _ _ _ _ _ _ _ h d v a
  obtain ⟨_,_,_,y,_⟩ := (inspect_iff _ _ _ _ _ _ _ d v).mp a
  exact Barrier.growing (implies_record h v d (bounded k x A) y (Cross.full k x))
    ((Nat.le_succ k).trans (size_lower p.2.2.2.1))

end
end Erdos1189.Tape
