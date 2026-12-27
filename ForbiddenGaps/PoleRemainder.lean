import ForbiddenGaps.PoleCoefficient

/-!
# A holomorphic remainder on a disk larger than the root modulus

A second divided difference removes the entire pole. The argument works on
a closed disk of positive radius R strictly greater than r. Only the
identity near the origin is needed for coefficient extraction.
-/
namespace ComponentAnalysis
open Counting ComponentSeries
open scoped Topology NNReal ENNReal
variable {K : Set ℕ} {n l : ℕ} {z : ℂ} {r R : ℝ}

open Metric Filter

/-- The analytic continuation of the regular part after the pole is subtracted. -/
noncomputable def remainder (K : Set ℕ) (r : ℝ) (z : ℂ) :=
  regular K z - dslope (quotient K r) (r : ℂ) z

/-- The quotient is holomorphic on any larger disk supplied by the
nonvanishing argument. -/
theorem quotient_diff (hr : r ∈ Set.Ioo 0 1) (hR : R < 1)
    (nz : ∀ z : ℂ, ‖z‖ ≤ R → slopeF K r z ≠ 0) :
    DifferentiableOn ℂ (quotient K r) (closedBall 0 R) := by
  have sub := closedBall_subset_ball (x := (0 : ℂ)) hR
  have top : DifferentiableOn ℂ (numerator K) (closedBall 0 R) := by
    intro z hz
    exact (diff_numerator K (by simpa [mem_ball] using sub hz)).differentiableWithinAt
  exact top.div ((slope_diff K hr).mono sub) (fun z hz =>
    nz z (by simpa [mem_closedBall] using hz))

/-- Subtracting the divided difference of the quotient leaves a
holomorphic function throughout the larger disk, including the root. -/
theorem remainder_diff (hr : r ∈ Set.Ioo 0 1) (lt : r < R) (hR : R < 1)
    (nz : ∀ z : ℂ, ‖z‖ ≤ R → slopeF K r z ≠ 0) :
    DifferentiableOn ℂ (remainder K r) (closedBall 0 R) := by
  have nb : closedBall (0 : ℂ) R ∈ 𝓝 (r : ℂ) := by
    apply closedBall_mem_nhds_of_mem
    simpa [mem_ball, Complex.norm_real, abs_of_pos hr.1] using lt
  have b : DifferentiableOn ℂ (regular K) (closedBall 0 R) := by
    intro z hz
    exact (diff_regular K (by simpa [mem_ball] using closedBall_subset_ball hR hz)).differentiableWithinAt
  exact b.sub ((Complex.differentiableOn_dslope nb).mpr (quotient_diff hr hR nz))

/-- The value of (r-z) times the jam series equals the quotient near zero. -/
theorem quotient_local (h0 : 0 ∉ K) (hr : r ∈ Set.Ioo 0 1) (root : realF K r = 1)
    (hz : 3 * ‖z‖ < 1) (small : ‖z‖ < r) :
    quotient K r z = ((r : ℂ)-z) * (generating K z - regular K z) := by
  rw [quotient, div_eq_iff (slope_nonzero hr root small.le), ← cleared_identity h0 hz]
  have e := slope_identity root z
  rw [show 1 - complexF K z = -((z-r) * slopeF K r z) by rw [e]; ring]
  ring

/-- On a neighborhood of the origin the analytic remainder equals the
ordinary generating function minus its principal part. -/
theorem local_subtraction (h0 : 0 ∉ K) (hr : r ∈ Set.Ioo 0 1) (root : realF K r = 1)
    (hz : 3 * ‖z‖ < 1) (small : ‖z‖ < r) :
    remainder K r z = generating K z - (leading K r : ℂ) * (1 - z / (r : ℂ))⁻¹ := by
  have ne : z - r ≠ 0 := by
    apply sub_ne_zero.mpr
    intro eq
    rw [eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1] at small
    exact lt_irrefl _ small
  have fct : (1 - z / (r : ℂ))⁻¹ = -(r : ℂ) / (z - r) := by
    have nz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    rw [← div_self nz, ← sub_div, inv_div]
    rw [show (r : ℂ) - z = -(z-r) by ring, div_neg, neg_div]
  have h := sub_smul_dslope (quotient K r) (r : ℂ) z
  rw [smul_eq_mul, quotient_at_root hr root, quotient_local h0 hr root hz small] at h
  rw [remainder, fct]
  apply mul_left_cancel₀ ne
  rw [mul_sub, h, mul_sub (z - r) (generating K z), mul_left_comm (z - r) (leading K r : ℂ),
    mul_div_cancel₀ _ ne]
  ring

end ComponentAnalysis
