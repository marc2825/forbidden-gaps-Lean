import ForbiddenGaps.PoleRemainder
import ForbiddenGaps.CoefficientTransfer

/-!
# Identification of the error coefficients in Paper I, Corollary 1.3(b)

The ordinary generating function and the pole term both converge near
zero. Their difference gives the Taylor coefficients of the holomorphic
remainder on the larger disk.
-/
namespace ComponentAnalysis
open Counting ComponentSeries
open scoped Topology NNReal ENNReal
variable {K : Set ℕ} {n l : ℕ} {z : ℂ} {r R : ℝ}

open FormalMultilinearSeries

/-- The error in the predicted count at total length n. -/
noncomputable def error (K : Set ℕ) (r : ℝ) (n : ℕ) :=
  (total K n : ℝ) - leading K r * (r⁻¹)^n

/-- The principal part is a geometric series with the normalization
appearing in the manuscript. -/
theorem pole_sum (K : Set ℕ) (hr : 0 < r) (hz : ‖z‖ < r) :
    HasSum (fun n : ℕ => ((leading K r * (r⁻¹)^n : ℝ) : ℂ) * z^n)
      ((leading K r : ℂ) * (1 - z / (r : ℂ))⁻¹) := by
  have lt : ‖z / (r : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_one hr]
    exact hz
  have h := (hasSum_geometric_of_norm_lt_one lt).mul_left (leading K r : ℂ)
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
    show z / (r : ℂ) = (r : ℂ)⁻¹ * z by rw [div_eq_mul_inv, mul_comm], mul_pow, mul_assoc] using h

/-- The scalar series of the errors sums to the holomorphic remainder
whenever both elementary series converge near the origin. -/
theorem error_sum (h0 : 0 ∉ K) (hr : r ∈ Set.Ioo 0 1) (root : realF K r = 1)
    (hz : 3 * ‖z‖ < 1) (small : ‖z‖ < r) :
    HasSum (fun n => (error K r n : ℂ) * z^n) (remainder K r z) := by
  have cnt := (eval_series (total K) z _).mp (eval_counts h0 hz)
  rw [local_subtraction h0 hr root hz small]
  simpa only [error, Complex.ofReal_sub, Complex.ofReal_natCast, sub_mul] using
    cnt.sub (pole_sum K hr.1 small)

/-- The error sequence is the scalar Taylor series of the remainder at zero. -/
theorem error_expansion (h0 : 0 ∉ K) (hr : r ∈ Set.Ioo 0 1) (root : realF K r = 1) :
    HasFPowerSeriesAt (remainder K r) (ofScalars ℂ (fun n => (error K r n : ℂ))) 0 := by
  apply local_expansion (d := min r (1/3)) (lt_min hr.1 (by norm_num))
  intro z hz
  obtain ⟨lt,small⟩ := lt_min_iff.mp hz
  exact error_sum h0 hr root (by linarith) lt

/-- The coefficients of the regularized series have a convergence radius
strictly larger than the modulus of the original pole. -/
theorem error_radius (h0 : 0 ∉ K) (hr : r ∈ Set.Ioo 0 1) (root : realF K r = 1) :
    ∃ R : ℝ, r < R ∧ R < 1 ∧ ∀ s : ℝ, 0 < s → s < R →
      Summable (fun n => |error K r n| * s^n) := by
  obtain ⟨R,lt,hR,nz⟩ := larger_disk hr root
  have pos := hr.1.trans lt
  have ext := extend_expansion pos (remainder_diff hr lt hR nz) (error_expansion h0 hr root)
  exact ⟨R,lt,hR,fun _ p u => weighted_summable pos ext p u⟩

/-- Paper I, the full error estimate with a single outer radius R
and a separate positive bound for each r < s < R. -/
theorem exponential_error (h0 : 0 ∉ K) (hr : r ∈ Set.Ioo 0 1) (root : realF K r = 1) :
    ∃ R : ℝ, r < R ∧ R < 1 ∧ ∀ s : ℝ, r < s → s < R →
      ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, |(total K n : ℝ) - leading K r * (r⁻¹)^n| ≤ M * (s⁻¹)^n := by
  obtain ⟨R,lt,hR,h⟩ := error_radius h0 hr root
  refine ⟨R,lt,hR,?_⟩
  intro s hs hR'
  have pos := hr.1.trans hs
  exact weighted_bound pos (h s pos hR')

end ComponentAnalysis
