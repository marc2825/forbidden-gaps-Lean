import ForbiddenGaps.HighPair

/-!
# Paths moving a boundary across a run, Paper II 5.1(c)

Run lengths at either side of the moving particle always add to the
original length. This avoids indexing paths by list positions.
-/
namespace TwoLeft
open Words Words.Letter Compartments
open TwoRight (pad pad_zero pad_succ pad_last swap_pre swap_pad)
variable {K : Set ℕ} {s v n q : ℕ} {x y w : Word}

/-- Moving the boundary one unit at a time gives the exact cost n*c. -/
theorem line {E : Word → Word → Prop} (f : ℕ → ℕ → Word) (n c : ℕ)
    (step : ∀ i j, i+j+1 = n → Steps E (f i (j+1)) (f (i+1) j) c) :
    Steps E (f 0 n) (f n 0) (n*c) := by
  have aux (k i : ℕ) (h : i+k = n) : Steps E (f i k) (f n 0) (k*c) := by
    induction k generalizing i with
    | zero =>
      rw [Nat.add_zero] at h
      rw [h,zero_mul]; exact .nil _
    | succ k ih =>
      rw [Nat.succ_mul,Nat.add_comm (k*c) c]
      exact (step i k (by omega)).join (ih (i+1) (by omega))
  exact aux n 0 (by omega)

/-- A one-swap instance of the line construction inside the induced graph. -/
theorem legal_line (f : ℕ → ℕ → Word) (n : ℕ)
    (step : ∀ i j, Swap (f i (j+1)) (f (i+1) j))
    (ok : ∀ i j, i+j = n → Admissible K (f i j)) :
    Steps (Edge (Admissible K)) (f 0 n) (f n 0) n := by
  have p := line (E := Edge (Admissible K)) f n 1 (fun i j h =>
    .cons ⟨ok _ _ (by omega),ok _ _ (by omega),step i j⟩ (.nil _))
  simpa using p

/-- Common R prefixes do not interfere with a swap. -/
theorem rights_swap (i : ℕ) (sw : Swap x y) : Swap (rights i x) (rights i y) :=
  swap_pre _ sw

/-- An initial run of R particles creates no new forbidden factor. -/
@[simp] theorem rights_good (i : ℕ) (w : Word) :
    Admissible K (rights i w) ↔ Admissible K w := by
  induction i with
  | zero => rfl
  | succ i ih => simp [rights_succ,admissible_cons,ih]

/-- The first R of a nonempty run has no leading vacancies. -/
@[simp] theorem lead_rights (i : ℕ) (w : Word) : lead (rights (i+1) w) = 0 := by
  rw [rights_succ,lead]

/-- Join two consecutive runs of vacancies. -/
theorem pad_add (a b : ℕ) (w : Word) : pad (a+b) w = pad a (pad b w) := by
  simp only [pad,List.replicate_add,List.append_assoc]

/-- A word L o^k R^i L R^j with a permitted k is legal, including i=0. -/
theorem alternating_good (h0 : 0 ∉ K) (free : v ∉ K) (i j : ℕ) :
    Admissible K (L :: pad v (rights i (L :: rights j []))) := by
  have e : Admissible K (L :: rights j []) := by
    cases j <;> simp [rights_succ,admissible_cons,first,lead,h0]
  rw [admissible_cons]
  refine ⟨?_,by rw [TwoRight.pad_legal,rights_good]; exact e⟩
  intro _ h
  cases i with
  | zero => simp at h
  | succ i => simpa using free

/-- Move the second L right through all q right particles, or reverse this
leg to remove the initial high bond. Common exterior padding is allowed. -/
theorem across_second (h0 : 0 ∉ K) (free : v ∉ K) (p q : ℕ) :
    Steps (Edge (Admissible K)) (pad p (L :: pad v (L :: rights q [])))
      (pad p (start v q)) q := by
  let f := fun i j => pad p (L :: pad v (rights i (L :: rights j [])))
  have sw (i j) : Swap (f i (j+1)) (f (i+1) j) := by
    unfold f
    rw [rights_succ j,rights_last i]
    exact swap_pad p (swap_pre [L] (swap_pad v (rights_swap i (Swap.mk [] _ L R (by decide)))))
  exact legal_line f q sw (fun i j _ => (TwoRight.pad_legal _ _).mpr
    (alternating_good h0 free i j))

/-- Slide the first L through the excess vacancies while the two L particles
are consecutive in the skeleton. -/
theorem shift_first (h0 : 0 ∉ K) (high : s < v) (q : ℕ) :
    Steps (Edge (Admissible K)) (L :: pad v (L :: rights q []))
      (pad (v-s) (L :: pad s (L :: rights q []))) (v-s) := by
  let t := L :: rights q []
  let f := fun i j => pad i (L :: pad j (pad s t))
  have sw (i j) : Swap (f i (j+1)) (f (i+1) j) := by
    unfold f
    rw [pad_succ j,pad_last i]
    exact swap_pad i (Swap.mk [] _ L o (by decide))
  have ok (i j) : Admissible K (f i j) := by
    have e : Admissible K t := by
      unfold t
      cases q <;> simp [rights_succ,admissible_cons,first,lead,h0]
    unfold f
    rw [TwoRight.pad_legal,admissible_cons]
    exact ⟨by simp [t],by simpa using e⟩
  have p := legal_line f (v-s) sw (fun i j _ => ok i j)
  unfold f at p
  rw [pad_zero,← pad_add,Nat.sub_add_cancel high.le,pad_zero] at p
  exact p

end TwoLeft
