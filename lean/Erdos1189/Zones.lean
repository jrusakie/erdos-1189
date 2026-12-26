import Erdos1189.Grid

/-! Disjoint gluing over one common exterior. The two tables of local
solutions store supports once the masks have been tested. -/
namespace Erdos1189.Grid
open Finset
abbrev Cut := ℕ × ℕ
def full : Options := fun d => range d
def zero : Price := fun _ _ => 0
def Regular (S : Mask) (a : Choice) := ∀ d ∈ S, a d < d
def Solves (H S : Mask) (a : Choice) := ∀ z ∈ H, ∃ d ∈ S, z % d = a d
def Possible (H S : Mask) := ∃ a, Regular S a ∧ Solves H S a

def finish (H : Mask) (F : Finset State) : Collection :=
  (F.filter (fun s => H ⊆ s.2.1)).image Prod.fst

theorem mem_finish {H U S : Mask} {c : Price} {K E : ℕ} :
    S ∈ finish H (table H U full c K E) ↔
      S ⊆ U ∧ S.card ≤ K ∧ ∃ a, Regular S a ∧ Solves H S a ∧ bill c S a ≤ E := by
  simp only [finish, mem_image, mem_filter, mem_table]
  constructor
  · rintro ⟨s,⟨⟨⟨cap,price⟩,sub,a,ha,eq⟩,hs⟩,rfl⟩
    have pe : s.2.1 = paint H s.1 a := congrArg (fun z : State => z.2.1) eq
    have be : s.2.2 = bill c s.1 a := congrArg (fun z : State => z.2.2) eq
    rw [pe] at hs
    exact ⟨sub,cap,a,fun d hd => mem_range.mp (ha d hd),
      fun z hz => (mem_paint.mp (hs hz)).2,be.symm.le.trans price⟩
  · rintro ⟨sub,cap,a,ha,hb,hc⟩
    exact ⟨record H c S a,⟨⟨⟨cap,hc⟩,sub,a,fun d hd => mem_range.mpr (ha d hd),rfl⟩,
      fun z hz => mem_paint.mpr ⟨hz,hb z hz⟩⟩,rfl⟩

def localBills (H U : Mask) (K : ℕ) := finish H (table H U full zero K 0)
@[simp] theorem bill_zero (S : Mask) (a : Choice) : bill zero S a = 0 := by
  simp [bill,zero]

theorem mem_local {H U S : Mask} {K : ℕ} :
    S ∈ localBills H U K ↔ S ⊆ U ∧ S.card ≤ K ∧ Possible H S := by
  simp only [localBills,mem_finish,bill_zero,le_refl,and_true,Possible]

def join (L R : Collection) : Collection :=
  L.biUnion fun A => ((R.filter fun B => Disjoint A B).image (fun B => A ∪ B))

theorem mem_join {L R : Collection} {S : Mask} :
    S ∈ join L R ↔ ∃ A ∈ L, ∃ B ∈ R, Disjoint A B ∧ A ∪ B = S := by
  simp only [join, mem_biUnion, mem_image, mem_filter, and_assoc]

def rest (W H : Mask) (j : Cut) (v : Bool) :=
  W.filter fun z => z ∉ H ∧ decide (z % j.1 = j.2) = v

def outside (U : Mask) (j : Cut) := U.filter fun d => ¬ j.1 ∣ d
def inside (U : Mask) (j : Cut) := U.filter fun d => j.1 ∣ d

def divided (W U : Mask) (K : ℕ) (j : Cut) : Collection :=
  (table W (outside U j) full zero K 0).biUnion fun s =>
    let F (v : Bool) := localBills (rest W s.2.1 j v) (inside U j) (K - s.1.card)
    (join (F true) (F false)).image (fun B => s.1 ∪ B)

theorem glue {H G A B : Mask} (dis : Disjoint A B)
    (l : Possible H A) (r : Possible G B) :
    Possible (H ∪ G) (A ∪ B) := by
  obtain ⟨a,ha,sa⟩ := l
  obtain ⟨b,hb,sb⟩ := r
  let f d := if d ∈ A then a d else b d
  refine ⟨f,fun d hd => ?_,fun z hz => ?_⟩
  · unfold f
    split
    · exact ha d ‹_›
    · exact hb d ((mem_union.mp hd).resolve_left ‹_›)
  · rcases mem_union.mp hz with hz|hz
    · obtain ⟨d,hd,h⟩ := sa z hz
      exact ⟨d,mem_union_left _ hd,by simpa [f,hd] using h⟩
    · obtain ⟨d,hd,h⟩ := sb z hz
      have hn : d ∉ A := fun h' => disjoint_left.mp dis h' hd
      exact ⟨d,mem_union_right _ hd,by simpa [f,hn] using h⟩

theorem divided_sound {W U S : Mask} {K : ℕ} {j : Cut}
    (h : S ∈ divided W U K j) : S ⊆ U ∧ Possible W S := by
  obtain ⟨s,hs,h⟩ := mem_biUnion.mp h
  obtain ⟨_,sub,a,ha,eq⟩ := mem_table.mp hs
  obtain ⟨D,hD,rfl⟩ := mem_image.mp h
  obtain ⟨A,hA,B,hB,dis,rfl⟩ := mem_join.mp hD
  obtain ⟨aU,_,sa⟩ := mem_local.mp hA
  obtain ⟨bU,_,sb⟩ := mem_local.mp hB
  have din := union_subset aU bU
  have inter : Disjoint s.1 (A ∪ B) := by
    exact disjoint_left.mpr fun d hd h' => (mem_filter.mp (sub hd)).2 (mem_filter.mp (din h')).2
  have se : Possible s.2.1 s.1 := by
    refine ⟨a,fun d hd => mem_range.mp (ha d hd),?_⟩
    have pe : s.2.1 = paint W s.1 a := congrArg (fun z : State => z.2.1) eq
    rw [pe]
    exact fun z hz => (mem_paint.mp hz).2
  obtain ⟨f,hf,sol⟩ := glue inter se (glue dis sa sb)
  refine ⟨union_subset (sub.trans (filter_subset _ _)) (din.trans (filter_subset _ _)),
    f,hf,fun z hz => sol z ?_⟩
  by_cases hh : z ∈ s.2.1
  · exact mem_union_left _ hh
  · apply mem_union_right
    simp [rest,hz,hh]
    tauto

def side (j : Cut) (a : Choice) (S : Mask) (v : Bool) :=
  S.filter fun d => j.1 ∣ d ∧ decide (a d % j.1 = j.2) = v

theorem slice {W S : Mask} {a : Choice} (ha : Regular S a) (sol : Solves W S a)
    (j : Cut) (v : Bool) :
    Possible (rest W (paint W (outside S j) a) j v) (side j a S v) := by
  refine ⟨a, fun d hd => ha d (mem_filter.mp hd).1,fun z hz => ?_⟩
  obtain ⟨hz,hn,he⟩ := mem_filter.mp hz
  obtain ⟨d,hd,h⟩ := sol z hz
  have dv : j.1 ∣ d := by
    by_contra hv
    exact hn (mem_paint.mpr ⟨hz,d,mem_filter.mpr ⟨hd,hv⟩,h⟩)
  have e : a d % j.1 = z % j.1 := by rw [← h, Nat.mod_mod_of_dvd _ dv]
  exact ⟨d,mem_filter.mpr ⟨hd,dv,by rwa [e]⟩,h⟩

theorem divided_complete {W U S : Mask} {a : Choice} {K : ℕ}
    (sub : S ⊆ U) (ha : Regular S a) (sol : Solves W S a)
    (j : Cut) (sizes : ∀ v, (outside S j).card + (side j a S v).card ≤ K) :
    S ∈ divided W U K j := by
  let C := outside S j
  let A := side j a S
  let s := record W zero C a
  have t : s ∈ table W (outside U j) full zero K 0 := by
    refine mem_table.mpr ⟨⟨le_trans (Nat.le_add_right _ _) (sizes true),
      by change bill zero C a ≤ 0; simp⟩,fun d hd => ?_,a,fun d hd => ?_,rfl⟩
    · exact mem_filter.mpr ⟨sub (mem_filter.mp hd).1,(mem_filter.mp hd).2⟩
    · exact mem_range.mpr (ha d (mem_filter.mp hd).1)
  have ht (v : Bool) : A v ∈ localBills (rest W s.2.1 j v) (inside U j) (K-s.1.card) := by
    refine mem_local.mpr ⟨fun d hd => ?_,?_,slice ha sol j v⟩
    · exact mem_filter.mpr ⟨sub (mem_filter.mp hd).1,(mem_filter.mp hd).2.1⟩
    · change (side j a S v).card ≤ K - (outside S j).card
      have := sizes v
      omega
  have dis : Disjoint (A true) (A false) := by
    refine disjoint_left.mpr fun d h g => ?_
    have eq := (mem_filter.mp h).2.2.symm.trans (mem_filter.mp g).2.2
    contradiction
  refine mem_biUnion.mpr ⟨s,t,mem_image.mpr
    ⟨_,mem_join.mpr ⟨_,ht true,_,ht false,dis,rfl⟩,?_⟩⟩
  change outside S j ∪ (side j a S true ∪ side j a S false) = S
  ext d
  simp [outside,side]
  tauto
end Erdos1189.Grid
