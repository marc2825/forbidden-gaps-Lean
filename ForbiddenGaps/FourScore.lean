import ForbiddenGaps.HighDistance

/-!
# A path statistic for Paper II, Proposition 6.2

For two particles of each type, count the vacancies between the Ls,
the vacancies between the Rs and the RL inversions. One move changes
at most one of these three terms.
-/
namespace Four
open Words Words.Letter Compartments Symmetry Classification
open TwoRight (pad pad_zero pad_succ pad_last swap_pre swap_pad)
variable {K : Set ℕ} {s v t n : ℕ} {u w : Word}

/-- The two endpoints also occur with a trailing run in the construction. -/
def state (t v c : ℕ) := R :: L :: pad t (L :: pad v (R :: pad c []))

/-- The intermediate LLRR word immediately before a middle flip. -/
def hub (p k r c : ℕ) := pad p (L :: pad k (L :: R :: pad r (R :: pad c [])))

/-- Flipping the middle pair at the hub creates two LR bonds. -/
def afterFlip (p k r c : ℕ) := pad p (L :: pad k (R :: L :: pad r (R :: pad c [])))

/-- The sum of the two vacancy counts and the inversion count. -/
def score (u : Word) := TwoLeft.holes u + TwoRight.inside u + TwoRight.rank u

/-- The score can decrease by at most one on every ambient edge. -/
theorem single (sw : Swap u w) : score u ≤ score w + 1 := by
  obtain ⟨p,q,x,y,ne⟩ := sw
  obtain ⟨_,_,_,_,_,_,_,_,h1,h2,r1,r2⟩ := TwoLeft.increments p (List.Perm.swap y x q)
  obtain ⟨_,_,_,_,_,_,_,i1,i2⟩ := TwoRight.offsets p (List.Perm.swap y x q)
  unfold TwoLeft.rank at r1 r2
  unfold score
  rw [h1,h2,r1,r2,i1,i2]
  cases x <;> cases y <;> try contradiction
  all_goals simp [TwoLeft.holes,TwoRight.inside,TwoRight.rank]
  all_goals first | omega | split_ifs <;> omega

/-- Every swap path pays for its net decrease in score. -/
theorem score_bound (p : Steps Swap u w n) : score u ≤ score w + n := by
  induction p with
  | nil => simp
  | cons e _ ih => have := single e; omega

/-- Endpoint score, including the two inversions. -/
theorem score_state (t v c : ℕ) : score (state t v c) = 2*t+v+2 := by
  simp [score,state,TwoLeft.holes,TwoLeft.pad_values,TwoRight.inside,TwoRight.rank]
  omega

/-- At the hub only the two inner runs contribute. -/
theorem score_hub (p k r c : ℕ) : score (hub p k r c) = k+r := by
  simp [score,hub,TwoLeft.holes,TwoLeft.pad_values,TwoRight.inside,TwoRight.rank]

/-- Reflection reverses the four exterior run lengths. -/
theorem reflect_hub (p k r c : ℕ) : sigma (hub p k r c) = hub c r k p := by
  simp [hub,pad,sigma_cons,sigma_append,sigma_replicate_o]

/-- Reflection exchanges the two new bonds. -/
theorem reflect_after (p k r c : ℕ) : sigma (afterFlip p k r c) = afterFlip c r k p := by
  simp [afterFlip,pad,sigma_cons,sigma_append,sigma_replicate_o]

/-- Reflection brings the final bond to the front. -/
theorem reflect_state (t v : ℕ) : sigma (state t v 0) = L :: pad v (R :: pad t [R,L]) := by
  simp [state,pad,sigma_cons,sigma_append,sigma_replicate_o]

end Four
