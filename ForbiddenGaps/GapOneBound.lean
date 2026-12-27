import ForbiddenGaps.BandTwelve

/-!
# Paper II, Theorem C.3, the linear bound on maximum pair excess
-/
namespace Batch
open Words Words.Letter Compartments Gaps Metrics Sweep Passage
variable {K : Set ℕ} {u v : Word} {a b c n : ℕ} {e : ℤ}

/-- The two allowed gaps suffice to pay just 12b above the ambient cost
between legal endpoints. -/
theorem star_cost
    (a : Admissible star u) (b : Admissible star v) (p : u.Perm v) :
    distance (edges star) u v ≤ distance Swap u v + 12*u.count o := by
  obtain ⟨k,le,r⟩ := Batch.star_counts a b p
  have d := (exact_of_steps r.steps).2 _ r.steps
  have l := skeleton_le p
  omega

/-- Paper II, Theorem C.3 and Proposition 4.2, improving the pair bound to 36n. The degenerate contents use binary isometry. -/
theorem main_cost (h0 : 0 ∉ K) (h1 : 1 ∉ K)
    (h : Pair K a b c (u,v)) :
    distance (edges K) u v ≤ distance Swap u v + 36*(a+b+c) := by
  by_cases z : a = 0
  · have miss : a*b*c = 0 := by simp [z]
    have eq : distance (edges K) u v = distance Swap u v :=
      binary_isometry h0 h.1 miss h.2.2.2
    exact eq.trans_le (Nat.le_add_right _ _)
  obtain ⟨x,y,xy,_,_,cost⟩ := reduce_to_packed h0 h1 h
  have d : distance (edges star) x y ≤ distance Swap x y + 12*x.count o :=
    Batch.star_cost xy.2.1.1 xy.2.2.1.1 xy.2.2.2
  have m : x.count o = b := xy.1.2.1
  unfold eta at cost
  omega

/-- For the attained signed maximum the same reduction gives 36n at every length. -/
theorem pair_bound (h0 : 0 ∉ K) (h1 : 1 ∉ K)
    (p : PairExcess K n e) : e ≤ 36*(n : ℤ) := by
  obtain ⟨⟨u,v⟩,h,rfl⟩ := p.1
  have a : Pair K (u.count L) (u.count o) (u.count R) (u,v) := ⟨⟨rfl,rfl,rfl⟩,h.2⟩
  have l := (word_length a.1).symm.trans h.1
  have d := Batch.main_cost h0 h1 a
  rw [l] at d
  dsimp only
  omega

end Batch
