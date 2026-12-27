import ForbiddenGaps.SeriesRecurrence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real evaluation of the isolated-gap series in Paper I, Corollary 1.3(b)

The weights are the same natural coefficients as in the formal series L.
On a closed interval strictly inside [0,1), geometric majorization gives
summability and continuity with no restriction on the forbidden set.
-/
namespace ComponentSeries
open Counting
variable {K : Set ℕ} {a b c n m h j t l : ℕ}

variable {x y r : ℝ}

/-- The i-th term of the real series for L. -/
noncomputable def realTerm (K : Set ℕ) (i : ℕ) (x : ℝ) := (atom K i : ℝ) * x ^ i

/-- The real sum L(x). Its use below is restricted to the interval of convergence. -/
noncomputable def realL (K : Set ℕ) (x : ℝ) := ∑' i, realTerm K i x

/-- The function f(x) = x + x³L(x) in the real root equation. -/
noncomputable def realF (K : Set ℕ) (x : ℝ) := x + x ^ 3 * realL K x

/-- All real summands are nonnegative on the nonnegative axis. -/
theorem term_nonneg (K : Set ℕ) (i : ℕ) (hx : 0 ≤ x) : 0 ≤ realTerm K i x :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)

/-- Uniform geometric majorization on any nonnegative interval [0,r]. -/
theorem term_bound (K : Set ℕ) (i : ℕ) (hx : 0 ≤ x) (le : x ≤ r) :
    ‖realTerm K i x‖ ≤ r ^ i := by
  rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg K i hx), realTerm]
  by_cases hi : Iso K i
  · rw [atom, if_pos hi, Nat.cast_one, one_mul]
    exact pow_le_pow_left₀ hx le i
  · rw [atom, if_neg hi, Nat.cast_zero, zero_mul]
    exact pow_nonneg (hx.trans le) i

/-- L converges throughout the nonnegative part of the open unit disk. -/
theorem real_summable (K : Set ℕ) (hx : 0 ≤ x) (h1 : x < 1) :
    Summable (fun i => realTerm K i x) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one hx h1)
    (fun i => term_bound K i hx le_rfl)

/-- The geometric majorant establishes continuity of L on [0,r] for r < 1. -/
theorem realL_continuous (K : Set ℕ) (hr : 0 ≤ r) (h1 : r < 1) :
    ContinuousOn (realL K) (Set.Icc 0 r) := by
  apply continuousOn_tsum (f := realTerm K) _ (summable_geometric_of_lt_one hr h1)
  · exact fun i x hx => term_bound K i hx.1 hx.2
  · intro i
    exact (continuous_const.mul (continuous_id.pow i)).continuousOn

/-- Continuity of the function in the real root equation. -/
theorem realF_continuous (K : Set ℕ) (hr : 0 ≤ r) (h1 : r < 1) :
    ContinuousOn (realF K) (Set.Icc 0 r) :=
  continuousOn_id.add ((continuousOn_id.pow 3).mul (realL_continuous K hr h1))

/-- At zero the linear term and the factor x³ both vanish. -/
theorem realF_zero (K : Set ℕ) : realF K 0 = 0 := by
  simp [realF]

/-- The isolated-gap sum is nonnegative on the nonnegative axis. -/
theorem realL_nonneg (K : Set ℕ) (hx : 0 ≤ x) : 0 ≤ realL K x :=
  tsum_nonneg (fun i => term_nonneg K i hx)

/-- Termwise comparison makes L nondecreasing on [0,1). -/
theorem realL_mono (K : Set ℕ) (hx : 0 ≤ x) (le : x ≤ y) (h1 : y < 1) :
    realL K x ≤ realL K y := by
  refine (real_summable K hx (le.trans_lt h1)).tsum_le_tsum ?_
    (real_summable K (hx.trans le) h1)
  intro i
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx le i) (Nat.cast_nonneg _)

/-- The linear term of f gives strict increase on [0,1). -/
theorem realF_strict (K : Set ℕ) : StrictMonoOn (realF K) (Set.Ico 0 1) := by
  intro x hx y hy lt
  exact add_lt_add_of_lt_of_le lt (mul_le_mul (pow_le_pow_left₀ hx.1 lt.le 3)
    (realL_mono K hx.1 lt.le hy.2) (realL_nonneg K hx.1) (pow_nonneg hy.1 _))

/-- Any one isolated gap contributes its full monomial to the sum. -/
theorem monomial_le (iso : Iso K l) (hx : 0 ≤ x) (h1 : x < 1) :
    x ^ l ≤ realL K x := by
  have e := (real_summable K hx h1).le_tsum l (fun i _ => term_nonneg K i hx)
  rw [realTerm, atom, if_pos iso, Nat.cast_one, one_mul] at e
  exact e

end ComponentSeries
