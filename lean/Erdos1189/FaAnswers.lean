import Erdos1189.FaLists

/-! The tests have one common index set throughout the computation. A deletion
disables a row only when scoring a placement. In particular every placement still
has a mark at that row, and a local result can contain deletions from the other side. -/
namespace Erdos1189.Fixed
open Finset Grid
open scoped Classical
noncomputable section

def probes (D : Mask) : Finset (Option ℕ) := insert none (D.image some)
def kept (S : Mask) (o : Option ℕ) := S.filter fun d => o ≠ some d
def answers (D H S : Mask) (a : Grid.Choice) :=
  (probes D).filter fun o => Solves H (kept S o) a

def totalAnswer (D H : Mask) (o : Option ℕ) :=
  o ∈ probes D ∧ ∃ a : Grid.Choice, Regular D a ∧ Solves H (kept D o) a

variable {D H S U : Mask} {o : Option ℕ} {a b : Grid.Choice}

theorem mem_answers : o ∈ answers D H S a ↔ o ∈ probes D ∧ Solves H (kept S o) a :=
  mem_filter

theorem regular_marks (ha : a ∈ allMarks S) : Regular S a :=
  fun d hd => mem_range.mp (cube_on ha d hd)

theorem narrow_marks (ha : Regular S a) : narrow S a ∈ allMarks S :=
  narrow_mem fun d hd => mem_range.mpr (ha d hd)

theorem lift_hits (sub : S ⊆ U) (same : ∀ d ∈ S, b d = a d)
    (sol : Solves H (kept S o) a) : Solves H (kept U o) b := by
  intro z hz
  obtain ⟨d,hd,hit⟩ := sol z hz
  obtain ⟨hd,pass⟩ := mem_filter.mp hd
  exact ⟨d,mem_filter.mpr ⟨sub hd,pass⟩,hit.trans (same d hd).symm⟩

theorem totalAnswer_iff (valid : ∀ d ∈ D, 1 < d) :
    totalAnswer D H o ↔ o ∈ probes D ∧ Possible H (kept D o) := by
  constructor
  · rintro ⟨probe,a,ha,sol⟩
    exact ⟨probe,a,fun d hd => ha d (mem_filter.mp hd).1,sol⟩
  rintro ⟨probe,a,ha,sol⟩
  let f (d : ℕ) := if d ∈ kept D o then a d else 0
  refine ⟨probe,f,fun d hd => ?_,fun z hz => ?_⟩
  · by_cases hk : d ∈ kept D o
    · simpa [f,hk] using ha d hk
    simpa [f,hk] using Nat.zero_lt_one.trans (valid d hd)
  obtain ⟨d,hd,h⟩ := sol z hz
  exact ⟨d,hd,by simpa [f,hd] using h⟩

theorem totalAnswer_period (valid : ∀ d ∈ D, 1 < d) :
    totalAnswer D (range (period D)) o ↔ o ∈ probes D ∧ IsCoveringSet (kept D o) := by
  rw [totalAnswer_iff valid, Grid.period_iff valid (show kept D o ⊆ D from filter_subset _ _)]

@[simp] theorem kept_none (S : Mask) : kept S none = S := by
  ext d
  simp [kept]

@[simp] theorem kept_some (S : Mask) (d : ℕ) : kept S (some d) = S.erase d := by
  ext u
  simp [kept,ne_comm,and_comm]

@[simp] theorem probe_none (D : Mask) : none ∈ probes D := mem_insert_self ..

@[simp] theorem probe_some {d : ℕ} : some d ∈ probes D ↔ d ∈ D := by
  simp [probes]

end
end Erdos1189.Fixed
