import ForbiddenGaps.WeightFunctions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Coefficient transfer for a holomorphic remainder in Paper I

A scalar power sum known only in a small neighborhood determines the Taylor
series uniquely. The Cauchy expansion on the larger disk then gives bounds
on those same coefficients.
-/
namespace ComponentAnalysis
open Counting ComponentSeries
open scoped Topology NNReal ENNReal
variable {K : Set ℕ} {n l : ℕ} {z : ℂ} {r R : ℝ}

open Filter FormalMultilinearSeries

/-- A scalar power sum valid on a positive disk gives a multilinear
Taylor expansion at its center. Convergence at half the radius supplies
the radius estimate required by the analytic API. -/
theorem local_expansion {a : ℕ → ℂ} {g : ℂ → ℂ} {d : ℝ} (hd : 0 < d)
    (hs : ∀ z : ℂ, ‖z‖ < d → HasSum (fun n => a n * z^n) (g z)) :
    HasFPowerSeriesAt g (ofScalars ℂ a) 0 := by
  let t : ℝ≥0 := ⟨d/2, (half_pos hd).le⟩
  have pos : 0 < t := half_pos hd
  have lt : (t : ℝ) < d := half_lt_self hd
  have at_t : ‖((t : ℝ) : ℂ)‖ = (t : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg t.2
  refine ⟨(t : ℝ≥0∞), ?_, ENNReal.coe_pos.mpr pos, ?_⟩
  · apply FormalMultilinearSeries.le_radius_of_summable_norm
    have h := (hs (t : ℝ) (at_t.trans_lt lt)).summable.norm
    simpa only [ofScalars_norm, norm_mul, norm_pow, at_t] using h
  · intro z hz
    have u : ‖z‖₊ < t := by simpa only [mem_emetric_ball_zero_iff, enorm_lt_coe] using hz
    have v : ‖z‖ < (t : ℝ) := u
    simpa only [ofScalars_apply_eq, smul_eq_mul, zero_add] using hs z (v.trans lt)

/-- Regard the positive radius as a nonnegative real for Mathlib's disk API. -/
def nnRadius (R : ℝ) (hR : 0 < R) : ℝ≥0 := ⟨R,hR.le⟩

/-- A holomorphic continuation to a closed disk enlarges the guaranteed
radius of the original scalar series, by uniqueness of expansion. -/
theorem extend_expansion {a : ℕ → ℂ} {g : ℂ → ℂ} (hR : 0 < R)
    (diff : DifferentiableOn ℂ g (Metric.closedBall 0 R))
    (h : HasFPowerSeriesAt g (ofScalars ℂ a) 0) :
    (nnRadius R hR : ℝ≥0∞) ≤ (ofScalars ℂ a).radius := by
  let t : ℝ≥0 := ⟨R,hR.le⟩
  have c := diff.hasFPowerSeriesOnBall (R := t) (show 0 < t from hR)
  rw [h.eq_formalMultilinearSeries c.hasFPowerSeriesAt]
  exact c.r_le

/-- For any interior positive radius, the absolute values of the
coefficients multiplied by powers of that radius are summable. -/
theorem weighted_summable {a : ℕ → ℝ} (hR : 0 < R)
    (rad : (nnRadius R hR : ℝ≥0∞) ≤
      (ofScalars ℂ (fun n => (a n : ℂ))).radius)
    (hr : 0 < r) (lt : r < R) : Summable (fun n => |a n| * r^n) := by
  let u : ℝ≥0 := ⟨r,hr.le⟩
  let t : ℝ≥0 := ⟨R,hR.le⟩
  have le : (u : ℝ≥0∞) < t := ENNReal.coe_lt_coe.mpr (show u < t from lt)
  have h := (ofScalars ℂ (fun n => (a n : ℂ))).summable_norm_mul_pow (le.trans_le rad)
  simpa only [ofScalars_norm, Complex.norm_real, Real.norm_eq_abs] using h

/-- An explicit all-index exponential error bound from the weighted sum. -/
theorem weighted_bound {a : ℕ → ℝ} (hr : 0 < r)
    (h : Summable (fun n => |a n| * r^n)) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, |a n| ≤ M * (r⁻¹)^n := by
  have nn (n : ℕ) : 0 ≤ |a n| * r^n := mul_nonneg (abs_nonneg _) (pow_nonneg hr.le _)
  refine ⟨(∑' n, |a n| * r^n) + 1, add_pos_of_nonneg_of_pos (tsum_nonneg nn) zero_lt_one, ?_⟩
  intro n
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr _)]
  exact (h.le_tsum n (fun i _ => nn i)).trans (le_add_of_nonneg_right zero_le_one)

/-- At an interior radius the signed weighted error tends to zero. -/
theorem weighted_zero {a : ℕ → ℝ} (hr : 0 < r)
    (h : Summable (fun n => |a n| * r^n)) :
    Tendsto (fun n => a n * r^n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr] using h.tendsto_atTop_zero

end ComponentAnalysis
