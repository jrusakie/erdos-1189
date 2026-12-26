import Erdos1189.Reroute
/-! An injection or a deficient set, with at most n+1 extensions per
augmentation at a prefix with n left rows. Subsets of rows are not scanned. -/
namespace Erdos1189.Transport.Direct
open Finset Grid
variable {A B C D G M R U T : Mask} {P F : Collection}
    {a b d u k x j n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

abbrev Report := Sum Mask (ℕ → ℕ)

def Checks (G D : Mask) : Report → Prop
  | .inl T => Deficient G D T
  | .inr f => Route G D f

def augment (M D : Mask) (f : ℕ → ℕ) : ℕ → Mask → (ℕ → ℕ → ℕ) → Report
  | 0,R,_ => .inl R
  | n+1,R,g =>
    match edge R (D \ M.image f) id with
    | some (u,d) => .inr (Function.update (g u) u d)
    | none =>
      match edge R (M \ R) f with
      | none => .inl R
      | some (u,b) =>
        augment M D f n (insert b R) (Function.update g b (Function.update (g u) u (f b)))

theorem augment_ok (z : a ∉ M) (p : Route M D f) (w : Waiting a M D R f g)
    (l : (M \ R).card < n) :
    Checks (insert a M) D (augment M D f n R g) := by
  induction n generalizing R g with
  | zero => omega
  | succ n ih =>
    rw [augment]
    split
    next u d e => exact completed_route w e
    next e =>
      split
      next y => exact stuck e y z w.1 w.2.1
      next u b y =>
        have m := (edge_hit y).2.1
        have h : M \ insert b R = (M \ R).erase b := by
          ext i
          simp only [mem_sdiff,mem_insert,mem_erase]
          tauto
        apply ih (rerouted p w y)
        rw [h]
        have := card_erase_add_one m
        omega

def extend (a : ℕ) (M D : Mask) (v : Report) : Report :=
  match v with
  | .inl T => .inl T
  | .inr f => augment M D f (M.card+1) {a} (fun _ => f)

theorem extend_ok {v : Report} (z : a ∉ M) (t : Checks M D v) :
    Checks (insert a M) D (extend a M D v) := by
  cases v with
  | inl t' =>
    change Deficient M D t' at t
    exact ⟨t.1.trans (subset_insert _ _),t.2⟩
  | inr f =>
    exact augment_ok z t (initial_route z t)
      (Nat.lt_succ_of_le (card_le_card sdiff_subset))

def walk (D : Mask) : List ℕ → Report
  | [] => .inr id
  | a :: xs => extend a xs.toFinset D (walk D xs)

theorem walk_ok (D : Mask) {xs : List ℕ} (h : xs.Nodup) :
    Checks xs.toFinset D (walk D xs) := by
  induction xs with
  | nil =>
    change Route [].toFinset D id
    simp [Route]
  | cons a xs ih =>
    obtain ⟨m,n⟩ := List.nodup_cons.mp h
    rw [walk,List.toFinset_cons]
    exact extend_ok (by simpa) (ih n)

def dispatch (G D : Mask) : Report := walk D (G.sort (· ≤ ·))

theorem dispatch_ok (G D : Mask) : Checks G D (dispatch G D) := by
  simpa only [dispatch,sort_toFinset] using walk_ok D (sort_nodup G (· ≤ ·))

def yes (G D : Mask) : Bool := (dispatch G D).isRight

theorem yes_iff : yes G D = true ↔ Leads G D := by
  have y := dispatch_ok G D
  unfold yes
  cases e : dispatch G D with
  | inl t =>
    rw [e] at y
    exact iff_of_false (by simp) (deficient_reject y)
  | inr f =>
    rw [e] at y
    exact iff_of_true rfl (Route.leads y)

def witness (G D : Mask) : Mask :=
  match dispatch G D with
  | .inl _ => ∅
  | .inr f => G.image f

theorem witness_ok (y : yes G D = true) :
    witness G D ⊆ D ∧ (witness G D).card = G.card ∧ Leads G (witness G D) := by
  have l := dispatch_ok G D
  unfold yes at y
  unfold witness
  cases e : dispatch G D with
  | inl t => simp [e] at y
  | inr f =>
    rw [e] at l
    change Route G D f at l
    exact ⟨image_subset_iff.mpr fun _ m => (l.2 _ m).1,card_image_of_injOn l.1,
      Route.leads (f:=f) ⟨l.1,fun i m => ⟨mem_image_of_mem _ m,(l.2 _ m).2⟩⟩⟩

end Erdos1189.Transport.Direct
