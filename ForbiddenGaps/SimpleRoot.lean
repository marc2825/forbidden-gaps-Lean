import ForbiddenGaps.WeightFunctions
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Simplicity of the positive root in Paper I, Corollary 1.3(b)

Subtract the identity from f before using monotonicity. This gives the
quantitative lower bound one on the derivative, which strict monotonicity
alone would not imply.
-/
namespace ComponentAnalysis
open Counting ComponentSeries
open scoped Topology NNReal ENNReal
variable {K : Set ℕ} {n l : ℕ} {z : ℂ} {r R : ℝ}

/-- The part of f beyond the linear term is nondecreasing on (0,1). -/
theorem nonlinear_mono (K : Set ℕ) :
    MonotoneOn (fun x : ℝ => realF K x - x) (Set.Ioo 0 1) := by
  intro x hx y hy le
  simp only [realF, add_sub_cancel_left]
  exact mul_le_mul (pow_le_pow_left₀ hx.1.le le 3)
    (realL_mono K hx.1.le le hy.2) (realL_nonneg K hx.1.le) (pow_nonneg hy.1.le 3)

/-- The complex and real definitions give the same derivative on the real interval. -/
theorem real_derivative (K : Set ℕ) (hr : r ∈ Set.Ioo 0 1) :
    HasDerivAt (realF K) (deriv (complexF K) (r : ℂ)).re r := by
  have hz : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    exact hr.2
  simpa only [complexF_real, Complex.ofReal_re] using
    (diff_F K hz).hasDerivAt.real_of_complex

/-- The complex derivative is real and agrees with the derivative on the real axis. -/
theorem derivative_cast (K : Set ℕ) (hr : r ∈ Set.Ioo 0 1) :
    deriv (complexF K) (r : ℂ) = ((deriv (realF K) r : ℝ) : ℂ) := by
  have hz : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    exact hr.2
  have h : HasDerivAt (fun x : ℝ => (realF K x : ℂ)) (deriv (complexF K) (r : ℂ)) r := by
    simpa only [complexF_real] using (diff_F K hz).hasDerivAt.comp_ofReal
  exact h.unique (real_derivative K hr).differentiableAt.hasDerivAt.ofReal_comp

/-- The real derivative is at least one at every interior point. -/
theorem derivative_lower (K : Set ℕ) (hr : r ∈ Set.Ioo 0 1) :
    1 ≤ deriv (realF K) r := by
  have e := (nonlinear_mono K).derivWithin_nonneg (x := r)
  rw [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hr)] at e
  have d := (real_derivative K hr).differentiableAt.hasDerivAt.sub (hasDerivAt_id' r)
  change 0 ≤ deriv (realF K - fun x : ℝ => x) r at e
  rw [d.deriv] at e
  exact sub_nonneg.mp e

/-- The level-one root is simple because the derivative of 1-f is nonzero. -/
theorem simple_zero (K : Set ℕ) (hr : r ∈ Set.Ioo 0 1) :
    deriv (fun z : ℂ => 1 - complexF K z) (r : ℂ) ≠ 0 := by
  have hz : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    exact hr.2
  have e := (diff_F K hz).hasDerivAt.const_sub 1
  rw [e.deriv, derivative_cast K hr]
  have p : 0 < deriv (realF K) r := lt_of_lt_of_le zero_lt_one (derivative_lower K hr)
  exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr p.ne')

end ComponentAnalysis
