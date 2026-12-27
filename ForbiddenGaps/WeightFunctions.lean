import ForbiddenGaps.ScalarEvaluation
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import ForbiddenGaps.DiskRoot
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Holomorphic sums of gap indicators in Paper I, Corollary 1.3(b)

The two indicator series converge throughout the unit disk. An explicit
lower bound on the radius of the multilinear series gives differentiability
at every interior point, including the positive root.
-/
namespace ComponentAnalysis
open Counting ComponentSeries
open scoped Topology NNReal ENNReal
variable {K : Set ℕ} {n l : ℕ} {z : ℂ} {r R : ℝ}

open FormalMultilinearSeries

/-- Evaluate a power series with natural coefficients as a complex sum. -/
noncomputable def value (a : ℕ → ℕ) (z : ℂ) := ∑' i, (a i : ℂ) * z ^ i

/-- The analytic series formed from the scalar coefficients has the same
sum as the scalar series. -/
theorem scalar_sum (a : ℕ → ℂ) (z : ℂ) :
    (ofScalars ℂ a).sum z = ∑' i, a i * z ^ i := by
  simp only [FormalMultilinearSeries.sum, ofScalars_apply_eq, smul_eq_mul]

/-- Indicators give an analytic radius of at least one. -/
theorem radius_one {a : ℕ → ℕ} (bound : ∀ i, a i ≤ 1) :
    1 ≤ (ofScalars ℂ (fun i => (a i : ℂ))).radius := by
  have u := (ofScalars ℂ (fun i => (a i : ℂ))).le_radius_of_bound
    (r := (1 : ℝ≥0)) 1 (by
      intro i
      rw [ofScalars_norm, Complex.norm_natCast]
      simpa using (show (a i : ℝ) ≤ 1 by exact_mod_cast bound i))
  simpa using u

/-- The sum of any natural indicator series is complex differentiable
everywhere inside the unit disk. -/
theorem diff_value {a : ℕ → ℕ} (bound : ∀ i, a i ≤ 1) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (value a) z := by
  let p := ofScalars ℂ (fun i => (a i : ℂ))
  have rad : 1 ≤ p.radius := radius_one bound
  have hz' : z ∈ EMetric.ball (0 : ℂ) p.radius := by
    rw [mem_emetric_ball_zero_iff]
    refine lt_of_lt_of_le ?_ rad
    simpa [enorm_eq_nnnorm] using (show (‖z‖₊ : ℝ≥0∞) < 1 by
      exact_mod_cast (show ‖z‖₊ < 1 from hz))
  have e : value a = p.sum := funext fun x => (scalar_sum _ x).symm
  rw [e]
  exact ((p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one rad)).analyticAt_of_mem
    hz').differentiableAt

/-- Absolute convergence is geometric for a binary coefficient sequence. -/
theorem indicator_eval {a : ℕ → ℕ} (bound : ∀ i, a i ≤ 1) (hz : ‖z‖ < 1) :
    Evaluates z (series a) (value a z) := by
  rw [eval_series]
  apply Summable.hasSum
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hz)
  intro i
  rw [norm_mul, Complex.norm_natCast, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) i)
    (by exact_mod_cast bound i)

/-- The right endpoint test for an isolated gap gives a binary weight. -/
theorem atom_le (K : Set ℕ) (i : ℕ) : atom K i ≤ 1 := by
  rw [atom]
  split <;> omega

/-- Each band minimum contributes at most one wall weight. -/
theorem wallAtom_le (K : Set ℕ) (i : ℕ) : wallAtom K i ≤ 1 := by
  rw [wallAtom]
  split <;> omega

/-- L is holomorphic throughout the open unit disk. -/
theorem diff_L (K : Set ℕ) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (complexL K) z :=
  diff_value (atom_le K) hz

/-- The function f whose level one locates the poles is holomorphic there. -/
theorem diff_F (K : Set ℕ) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (complexF K) z :=
  differentiableAt_id.add ((differentiableAt_id.pow 3).mul (diff_L K hz))

/-- G evaluates to the geometric sum on the open unit disk. -/
theorem eval_G (hz : ‖z‖ < 1) : Evaluates z G (1-z)⁻¹ := by
  unfold Evaluates
  simpa only [coeff_G, Rat.cast_one, one_mul] using hasSum_geometric_of_norm_lt_one hz

/-- The evaluation of the formal series f agrees with the previous
definition used in the root uniqueness theorem. -/
theorem eval_f (K : Set ℕ) (hz : ‖z‖ < 1) : Evaluates z (f K) (complexF K z) :=
  (eval_X z).add (((eval_X z).pow 3).mul (indicator_eval (atom_le K) hz))

end ComponentAnalysis
