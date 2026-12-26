import Erdos1189.Selectors

/-! The two-selector construction. Necessity tests a newly chosen
placement at every pair of leaves; no old residues are held fixed. -/
namespace Erdos1189.Box.Group
open Finset
open scoped Classical
noncomputable section

abbrev Nodes (J I K L : Type) := Node J I ⊕ Node K L
abbrev Rows (J I K L : Type) := Family J I ⊕ Family K L ⊕ (J × I) × (K × L)
variable {J I K L : Type}
  [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]
  [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]

def finalRow (i : J × I) (j : K × L) : Rows J I K L := .inr (.inr (i,j))

def product (g : Group J I) (h : Group K L) : Plan (Nodes J I K L) (Rows J I K L) where
  size := Sum.elim g.level h.level
  scope := Sum.elim (fun r => (g.plan.scope r).image Sum.inl) (Sum.elim
    (fun s => (h.plan.scope s).image Sum.inr)
    fun ij => {Sum.inl (leaf ij.1),Sum.inr (leaf ij.2)})
  quota := Sum.elim g.plan.quota (Sum.elim h.plan.quota fun ij => g.d ij.1 * h.d ij.2)

theorem product_can (g : Group J I) (h : Group K L) : Can (g.product h) := by
  let M : Marks (Nodes J I K L) (Rows J I K L) := Sum.elim
    (fun r => (g.central r).image fun b => Sum.elim b (fun _ => 0))
    (Sum.elim (fun s => (h.central s).image fun c => Sum.elim (fun _ => 0) c)
      fun ij => duo (.inl (leaf ij.1)) (.inr (leaf ij.2))
        (range (g.d ij.1) ×ˢ range (h.d ij.2)))
  refine ⟨M,?_,?_⟩
  · rintro (r| (s| ⟨i,j⟩))
    · exact card_image_le.trans (central_within g r)
    · exact card_image_le.trans (central_within h s)
    · refine le_trans (duo_le (Sum.inl (leaf i) : Nodes J I K L)
        (Sum.inr (leaf j)) (range (g.d i) ×ˢ range (h.d j))) ?_
      simp [product]
  intro x hx
  by_cases a : Hits g.plan g.central (left x)
  · obtain ⟨r,z,hz,hag⟩ := a
    refine ⟨.inl r,_,mem_image.mpr ⟨z,hz,rfl⟩,?_⟩
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact hag i hi
  by_cases a' : Hits h.plan h.central (right x)
  · obtain ⟨s,z,hz,hag⟩ := a'
    refine ⟨.inr (.inl s),_,mem_image.mpr ⟨z,hz,rfl⟩,?_⟩
    intro w hw
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    exact hag j hj
  obtain ⟨i,hi⟩ := directs (fun u => hx (.inl u)) a
  obtain ⟨j,hj⟩ := directs (fun v => hx (.inr v)) a'
  exact ⟨finalRow i j,duo_hit (V:=Nodes J I K L) (A:=range (g.d i) ×ˢ range (h.d j))
    (x:=x) (i:=Sum.inl (leaf i)) (j:=Sum.inr (leaf j))
    (by simp) (mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩)⟩

def west (M : Marks (Nodes J I K L) (Rows J I K L)) : Loads J I :=
  fun r => (M (.inl r)).image left
def east (M : Marks (Nodes J I K L) (Rows J I K L)) : Loads K L :=
  fun s => (M (.inr (.inl s))).image right
def cross (M : Marks (Nodes J I K L) (Rows J I K L)) (i : J × I) (j : K × L) :=
  (M (finalRow i j)).image fun a => (a (.inl (leaf i)),a (.inr (leaf j)))

theorem product_miss {g : Group J I} {h : Group K L}
    {M : Marks (Nodes J I K L) (Rows J I K L)}
    (cover : Covers (g.product h) M)
    {x : Vector (Node J I)} {y : Vector (Node K L)}
    (ax : Valid g.plan.size x ∧ ¬ Hits g.plan (west M) x)
    (ay : Valid h.plan.size y ∧ ¬ Hits h.plan (east M) y)
    (avoid : ∀ i j, (x (leaf i),y (leaf j)) ∉ cross M i j) : False := by
  have v : Valid (g.product h).size (Sum.elim x y) := by
    rintro (i|j)
    · exact ax.1 i
    · exact ay.1 j
  obtain ⟨(r| (s| ⟨i,j⟩)),a,ha,ag⟩ := cover _ v
  · exact ax.2 ⟨r,_,mem_image.mpr ⟨a,ha,rfl⟩,fun i hi =>
      ag (.inl i) (mem_image_of_mem _ hi)⟩
  · exact ay.2 ⟨s,_,mem_image.mpr ⟨a,ha,rfl⟩,fun j hj =>
      ag (.inr j) (mem_image_of_mem _ hj)⟩
  · exact avoid i j (mem_image.mpr ⟨a,ha,Prod.ext
      (ag (.inl (leaf i)) (mem_insert_self ..)).symm
      (ag (.inr (leaf j)) (mem_insert_of_mem (mem_singleton_self _))).symm⟩)

structure Compatible (g : Group J I) (h : Group K L) (R b : ℕ) : Prop where
  a : g.Ready R b
  c : h.Ready R b
  pos : 0 < R
  small : ∀ i j, g.d i * h.d j ≤ b
  budget : 4 * (Fintype.card (J × I) + Fintype.card (K × L)) * b ≤ R * R

theorem all_paths {g : Group J I} {h : Group K L} {R b : ℕ} (co : g.Compatible h R b)
    {M : Marks (Nodes J I K L) (Rows J I K L)}
    (wm : Within (g.product h) M) (cover : Covers (g.product h) M)
    (i : J × I) (j : K × L) :
    g.Trail (west M) i ∧ h.Trail (east M) j ∧
      (M (finalRow i j)).card = g.d i * h.d j := by
  obtain ⟨p,a,X,hx,sx,lx,ax⟩ := point co.a (west M)
    (fun r => card_image_le.trans (wm (.inl r))) i
  obtain ⟨q,c,Y,hy,sy,ly,ay⟩ := point co.c (east M)
    (fun s => card_image_le.trans (wm (.inr (.inl s)))) j
  have wb (u v) : (cross M u v).card ≤ g.d u * h.d v :=
    card_image_le.trans (wm (finalRow u v))
  have le : (X i).card * (Y j).card ≤ (cross M i j).card := by
    by_contra! over
    obtain ⟨x,y,h₁,h₂,avoid⟩ := Binary.escape X Y (cross M) i j R b co.pos lx ly
      (fun u v => (wb u v).trans (co.small u v)) co.budget over
    exact product_miss cover (ax x h₁) (ay y h₂) avoid
  have top := le.trans (wb i j)
  refine ⟨?_,?_,le_antisymm (wm _) ?_⟩
  · by_contra bad
    exact top.not_gt ((Nat.mul_lt_mul_of_pos_right (sx bad) (co.c.pos j)).trans_le
      (Nat.mul_le_mul_left _ hy))
  · by_contra bad
    exact top.not_gt ((Nat.mul_lt_mul_of_pos_left (sy bad) (co.a.pos i)).trans_le
      (Nat.mul_le_mul_right _ hx))
  · exact (Nat.mul_le_mul hx hy).trans (le.trans card_image_le)

theorem full_trails [Nonempty J] [Nonempty I] {g : Group J I} {M : Loads J I}
    (all : ∀ i, g.Trail M i) : ∀ r, (M r).card = g.plan.quota r := by
  obtain ⟨u⟩ := (inferInstance : Nonempty (J × I))
  rintro (_| (j| (j| i)))
  · exact (all u).1
  · exact (all (j,u.2)).2.1
  · exact (all (j,u.2)).2.2.1
  · exact (all i).2.2.2

theorem product_critical [Nonempty J] [Nonempty I] [Nonempty K] [Nonempty L]
    {g : Group J I} {h : Group K L} {R b : ℕ} (co : g.Compatible h R b) :
    Critical (g.product h) := by
  refine ⟨product_can g h,?_⟩
  intro M wm cm
  have t := all_paths co wm cm
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (J × I))
  obtain ⟨j₀⟩ := (inferInstance : Nonempty (K × L))
  rintro (r| (s| ⟨i,j⟩))
  · exact le_antisymm (wm _) ((full_trails (fun i => (t i j₀).1) r).symm.le.trans card_image_le)
  · exact le_antisymm (wm _) ((full_trails (fun j => (t i₀ j).2.1) s).symm.le.trans card_image_le)
  · exact (t i j).2.2
end
end Erdos1189.Box.Group
