import ForbiddenGaps.BatchJoin

/-!
# Conditional conclusion of Paper II, Theorem C.3

Batch.right_batch discharges the hypothesis Cleaning.RightBatch.
-/
namespace Cleaning
open Words Words.Letter Compartments Gaps Metrics Sweep Passage
variable {K : Set ℕ} {u v : Word} {a b c n : ℕ} {e : ℤ}

/-- The two allowed gaps suffice to pay just 20b above the ambient cost
between legal endpoints, conditional on the right batch. -/
theorem star_cost (batch : RightBatch)
    (a : Admissible star u) (b : Admissible star v) (p : u.Perm v) :
    distance (edges star) u v ≤ distance Swap u v + 20*u.count o := by
  obtain ⟨k,le,r⟩ := star_counts batch a b p
  have d := (exact_of_steps r.steps).2 _ r.steps
  have l := skeleton_le p
  omega

/-- Paper II, Theorem C.3 and Proposition 4.2, final pair bound with its
batch input made explicit. The degenerate contents use binary isometry. -/
theorem main_cost (batch : RightBatch) (h0 : 0 ∉ K) (h1 : 1 ∉ K)
    (h : Pair K a b c (u,v)) :
    distance (edges K) u v ≤ distance Swap u v + 44*(a+b+c) := by
  by_cases z : a = 0
  · have miss : a*b*c = 0 := by simp [z]
    have eq : distance (edges K) u v = distance Swap u v :=
      binary_isometry h0 h.1 miss h.2.2.2
    exact eq.trans_le (Nat.le_add_right _ _)
  obtain ⟨x,y,xy,_,_,cost⟩ := reduce_to_packed h0 h1 h
  have d : distance (edges star) x y ≤ distance Swap x y + 20*x.count o :=
    star_cost batch xy.2.1.1 xy.2.2.1.1 xy.2.2.2
  have m : x.count o = b := xy.1.2.1
  unfold eta at cost
  omega

/-- For the attained signed maximum the same reduction yields 44n.
This is an implication from the batch hypothesis for all word lengths. -/
theorem pair_bound (batch : RightBatch) (h0 : 0 ∉ K) (h1 : 1 ∉ K)
    (p : PairExcess K n e) : e ≤ 44*(n : ℤ) := by
  obtain ⟨⟨u,v⟩,h,rfl⟩ := p.1
  have a : Pair K (u.count L) (u.count o) (u.count R) (u,v) := ⟨⟨rfl,rfl,rfl⟩,h.2⟩
  have l := (word_length a.1).symm.trans h.1
  have d := main_cost batch h0 h1 a
  rw [l] at d
  dsimp only
  omega

end Cleaning
