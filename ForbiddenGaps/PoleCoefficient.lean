import ForbiddenGaps.RootNeighborhood
import ForbiddenGaps.LengthEvaluation
import Mathlib.Tactic.FieldSimp

/-!
# The constant in the principal part of Paper I, Corollary 1.3(b)

Multiplying the singular summand by r-z leaves a holomorphic quotient.
Its value at r is rC, so the principal part has positive coefficient C
in the normalization 1/(1-z/r).
-/
namespace ComponentAnalysis
open Counting ComponentSeries
open scoped Topology NNReal ENNReal
variable {K : Set ℕ} {n l : ℕ} {z : ℂ} {r R : ℝ}

/-- The explicit positive coefficient in the asymptotic equivalent. -/
noncomputable def leading (K : Set ℕ) (r : ℝ) :=
  1 / (r^2 * (1-r)^2 * deriv (realF K) r)

/-- The quotient after removing the linear factor r-z of the denominator. -/
noncomputable def quotient (K : Set ℕ) (r : ℝ) (z : ℂ) :=
  numerator K z / slopeF K r z

/-- The constant multiplying the geometric pole is strictly positive. -/
theorem leading_pos (K : Set ℕ) (hr : r ∈ Set.Ioo 0 1) : 0 < leading K r :=
  one_div_pos.mpr (mul_pos (mul_pos (pow_pos hr.1 _) (pow_pos (sub_pos.mpr hr.2) _))
    (lt_of_lt_of_le zero_lt_one (derivative_lower K hr)))

/-- At the positive root, L(r) can be eliminated in favor of r. -/
theorem L_at_root (hr : r ∈ Set.Ioo 0 1) (root : realF K r = 1) :
    complexL K (r : ℂ) = (1 - (r : ℂ)) / (r : ℂ)^3 := by
  have h := cast_root root
  rw [complexF] at h
  rw [eq_div_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.1.ne')), mul_comm,
    eq_sub_iff_add_eq, add_comm]
  exact h

/-- Evaluation of the holomorphic quotient determines the principal part. -/
theorem quotient_at_root (hr : r ∈ Set.Ioo 0 1) (root : realF K r = 1) :
    quotient K r (r : ℂ) = (r : ℂ) * (leading K r : ℂ) := by
  have u : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have v : 1 - (r : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hr.2).ne'
  have d : ((deriv (realF K) r : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (derivative_lower K hr)).ne'
  rw [quotient, numerator, L_at_root hr root, slopeF, dslope_same, derivative_cast K hr]
  simp only [leading, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_sub]
  field_simp

/-- The singular summand has a nonzero numerator after division by the
nonvanishing factor, so the simple pole cannot cancel. -/
theorem quotient_ne_zero (hr : r ∈ Set.Ioo 0 1) (root : realF K r = 1) :
    quotient K r (r : ℂ) ≠ 0 := by
  rw [quotient_at_root hr root]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.1.ne')
    (Complex.ofReal_ne_zero.mpr (leading_pos K hr).ne')

end ComponentAnalysis
