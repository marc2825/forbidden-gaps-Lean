import ForbiddenGaps.LowAccess
import ForbiddenGaps.BinaryAmbient

/-!
# Linear diameter excess whenever gap one is allowed, Paper II
-/
namespace Metrics
open Words Words.Letter Counting Classification Compartments
variable {K : Set ℕ} {a b c n d v : ℕ} {e : ℤ}

/-- Combining the mixed and binary cases gives a uniform bound for every
content with zero and one allowed. -/
theorem diameter_gap_one (h0 : 0 ∉ K) (h1 : 1 ∉ K) (m : Diameter K a b c d) :
    d ≤ B a b c + 12*(a+b+c) := by
  by_cases mix : 0 < a*c
  · have g := low_upper h0 h1 mix m
    rw [show B a b c = b*(a+c)+a*c by unfold B; ring]
    exact g.1.trans g.2
  obtain ⟨p,h,rfl⟩ := m.1
  have miss : a*b*c = 0 := by rw [Nat.mul_right_comm]; simp [Nat.eq_zero_of_not_pos mix]
  dsimp only
  rw [binary_isometry h0 h.1 miss h.2.2.2]
  exact (ambient_le h.1 (content_step h.1 h.2.2.2)).trans (Nat.le_add_right _ _)

/-- The upper bound holds for the attained signed maximum at every length. -/
theorem excess_gap_one (h0 : 0 ∉ K) (h1 : 1 ∉ K) (x : DiameterExcess K n e) :
    e ≤ 12*(n : ℤ) := by
  obtain ⟨a,b,c,d,len,m,eq⟩ := x.1
  have g := diameter_gap_one h0 h1 m
  rw [len] at g
  omega

/-- Theorem 1.1, the diameter column of the multiple-band row when
zero and one are allowed. The threshold depends only on one high value. -/
theorem linear_diameter (h0 : 0 ∉ K) (h1 : 1 ∉ K) (free : v ∉ K)
    (high : v ∉ bandOf K 0) (hn : 6*v+4 ≤ n) (x : DiameterExcess K n e) :
    (n : ℤ) ≤ 2*e ∧ e ≤ 12*(n : ℤ) := by
  obtain ⟨_,y⟩ := (excess_exists h0 n).1
  exact ⟨(multiple_lower h0 free high hn x y).1,excess_gap_one h0 h1 x⟩

/-- For the forbidden set {2}, E lies between n−7 and 12n from n=6.
The eventual equality proposed in the paper is not assumed. -/
theorem two_diameter (hn : 6 ≤ n) (x : DiameterExcess {2} n e) :
    (n : ℤ)-7 ≤ e ∧ e ≤ 12*(n : ℤ) := by
  have cut : TwoLeft.Cut {2} 1 := by
    refine ⟨fun i h => ?_,rfl⟩
    change i ≠ 2
    omega
  have low := excess_high_band (TwoLeft.cut_iff.mp cut) (show 1 < 3 by decide)
    (by decide) (q := n-5) (by omega)
    ((show n-5+3+2=n by omega).symm ▸ x)
  exact ⟨by omega,excess_gap_one (by decide) (by decide) x⟩

end Metrics
