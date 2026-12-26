import Erdos1189.Canonical
import Erdos1189.Cycles

/-! Optional reduction of the initial universe to maximal pools of
divisors. Every possible cardinality through k must be protected. -/
namespace Erdos1189.Transport
open Finset Grid
variable {A U S : Mask} {d x n k q : ℕ} {F G : Collection}

def Adequate (k x : ℕ) (G : Collection) :=
  (∀ U ∈ G, U ⊆ Icc 2 x) ∧ (∀ S, IsIrreducibleCoveringSet S → S.card ≤ k →
    (∀ d ∈ S, d ≤ x) → ∃ U ∈ G, S ⊆ U)

def tables (k : ℕ) (G : Collection) :=
  G.biUnion fun U => pivots (range (period U)) U k (threshold k) (cuts (width k))

private theorem via_parts (T : ℕ) (J : Finset Cut) {f : Mask → Collection} (g : Adequate k x G)
    (r : ∀ U ∈ G, Retains (f U)
      (portfolio (range (period U)) U k T J)) :
    Represents k x (G.biUnion f) := by
  have good (U) (e : U ∈ G) : ∀ d ∈ U, 1 < d :=
    fun d hd => (mem_Icc.mp (g.1 _ e hd)).1
  constructor
  · intro A h
    obtain ⟨U,e,m⟩ := mem_biUnion.mp h
    obtain ⟨sub,cap,p⟩ := (dichotomy (W:=range (period U)) (U:=U) (S:=A) (k:=k) (T:=T) (J:=J)).mp ((r U e).1 m)
    exact ⟨(period_iff (good U e) sub).mp p,cap,fun d hd => (mem_Icc.mp (g.1 U e (sub hd))).2⟩
  · rintro A ⟨c,cap,bnd⟩
    obtain ⟨B,hb,ir⟩ := reduce_to_irreducible c
    have le := (card_le_card hb).trans cap
    obtain ⟨U,e,sb⟩ := g.2 B ir le (fun d hd => bnd _ (hb hd))
    obtain ⟨C,cb,hc⟩ := (r U e).2 B (dichotomy.mpr
      ⟨sb,le,(period_iff (good U e) sb).mpr ir.1⟩)
    exact ⟨C,mem_biUnion.mpr ⟨U,e,hc⟩,sub_leads (cb.trans hb)⟩

theorem Adequate.rep (g : Adequate k x G) : Represents k x (tables k G) := by
  unfold tables
  apply via_parts (threshold k) (cuts (width k)) g
  exact fun U e => pivots_retains (fun d hd => Nat.zero_lt_one.trans (mem_Icc.mp (g.1 U e hd)).1)

def windows (k x : ℕ) := ((Icc 1 (2^(k-1))).filter fun N =>
  cost N < k ∧ 5 ≤ (candidates x N).card ∧
  ∀ p ∈ N.primeFactors, p^(N.factorization p + 1) ≤ x).image (candidates x)

theorem adequate_windows (k x : ℕ) : Adequate k x (windows k x) := by
  constructor
  · intro U hu
    obtain ⟨N,_,rfl⟩ := mem_image.mp hu
    exact fun _ e => (mem_filter.mp (mem_filter.mp e).1).1
  · intro S ir b h
    obtain ⟨e,sub⟩ := eligible ir rfl h
    obtain ⟨l,c,t,q⟩ := mem_filter.mp e
    refine ⟨_,mem_image.mpr ⟨period S,mem_filter.mpr ⟨?_,c.trans_le b,
      (at_least_five ir).trans t,q⟩,rfl⟩,sub⟩
    obtain ⟨lo,hi⟩ := mem_Icc.mp l
    exact mem_Icc.mpr ⟨lo,hi.trans (Nat.pow_le_pow_right (by decide)
      (Nat.sub_le_sub_right b 1))⟩

def widest (G : Collection) := G.filter fun U => ∀ V ∈ G, ¬U ⊂ V

theorem Adequate.wide (g : Adequate k x G) : Adequate k x (widest G) := by
  refine ⟨fun U hu => g.1 U (mem_filter.mp hu).1,fun S h c e => ?_⟩
  obtain ⟨U,m,t⟩ := g.2 S h c e
  have n : (G.filter (fun V => U ⊆ V)).Nonempty :=
    ⟨U,mem_filter.mpr ⟨m,Subset.rfl⟩⟩
  obtain ⟨V,v,mx⟩ := exists_max_image _ card n
  obtain ⟨a,b⟩ := mem_filter.mp v
  exact ⟨V,mem_filter.mpr ⟨a,fun D md sv =>
    (card_lt_card sv).not_ge (mx D (mem_filter.mpr ⟨md,b.trans sv.1⟩))⟩,t.trans b⟩

theorem period_basis (k x : ℕ) :
    basis (tables k (widest (windows k x))) = basis (top k x) :=
  (adequate_windows k x).wide.rep.canonical (at_top _ _)

end Erdos1189.Transport
