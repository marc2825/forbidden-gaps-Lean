import ForbiddenGaps.SimpleRoot
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# A larger disk free of other roots in Paper I, Corollary 1.3(b)

Factoring f(z)-1 by its divided difference removes the known simple zero.
Compactness then enlarges the disk on which the quotient never vanishes.
-/
namespace ComponentAnalysis
open Counting ComponentSeries
open scoped Topology NNReal ENNReal
variable {K : Set ℕ} {n l : ℕ} {z : ℂ} {r R : ℝ}

open Metric

/-- The divided difference of f, filled in by its derivative at r. -/
noncomputable def slopeF (K : Set ℕ) (r : ℝ) := dslope (complexF K) (r : ℂ)

/-- The real root defines a complex root. -/
theorem cast_root (root : realF K r = 1) : complexF K (r : ℂ) = 1 := by
  rw [complexF_real, root, Complex.ofReal_one]

/-- The divided difference factors the denominator everywhere, even at r. -/
theorem slope_identity (root : realF K r = 1) (z : ℂ) :
    (z - r) * slopeF K r z = complexF K z - 1 := by
  simpa only [slopeF, smul_eq_mul, cast_root root] using
    sub_smul_dslope (complexF K) (r : ℂ) z

/-- The divided difference is holomorphic throughout the open unit disk. -/
theorem slope_diff (K : Set ℕ) (hr : r ∈ Set.Ioo 0 1) :
    DifferentiableOn ℂ (slopeF K r) (ball 0 1) := by
  have u : ball (0 : ℂ) 1 ∈ 𝓝 (r : ℂ) := by
    apply isOpen_ball.mem_nhds
    simpa [mem_ball, Complex.norm_real, abs_of_pos hr.1] using hr.2
  apply (Complex.differentiableOn_dslope u).mpr
  intro z hz
  exact (diff_F K (by simpa [mem_ball] using hz)).differentiableWithinAt

/-- Uniqueness on the closed disk and the derivative at r exclude
all zeros of the divided difference there. -/
theorem slope_nonzero (hr : r ∈ Set.Ioo 0 1) (root : realF K r = 1)
    (hz : ‖z‖ ≤ r) : slopeF K r z ≠ 0 := by
  intro bad
  have eq := slope_identity root z
  rw [bad, mul_zero] at eq
  have u := disk_unique hr ((root_iff K r).mp root) hz (sub_eq_zero.mp eq.symm)
  rw [u, slopeF, dslope_same, derivative_cast K hr] at bad
  have p := lt_of_lt_of_le zero_lt_one (derivative_lower K hr)
  exact (Complex.ofReal_ne_zero.mpr p.ne') bad

/-- On the unit disk the nonvanishing set of the divided difference is open. -/
theorem slope_open (K : Set ℕ) (hr : r ∈ Set.Ioo 0 1) :
    IsOpen {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ slopeF K r z ≠ 0} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hz,ne⟩
  have nb := isOpen_ball.mem_nhds hz
  have cont := (slope_diff K hr).differentiableAt nb |>.continuousAt
  exact Filter.inter_mem nb (cont.eventually_ne ne)

/-- There is a strictly larger closed disk, still inside the unit disk,
on which the divided difference does not vanish. -/
theorem larger_disk (hr : r ∈ Set.Ioo 0 1) (root : realF K r = 1) :
    ∃ R : ℝ, r < R ∧ R < 1 ∧ ∀ z : ℂ, ‖z‖ ≤ R → slopeF K r z ≠ 0 := by
  have sub : closedBall (0 : ℂ) r ⊆ {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ slopeF K r z ≠ 0} := by
    intro z hz
    exact ⟨closedBall_subset_ball hr.2 hz, slope_nonzero hr root
      (by simpa [mem_closedBall] using hz)⟩
  obtain ⟨δ,hd,hsub⟩ := (isCompact_closedBall (0 : ℂ) r).exists_cthickening_subset_open
    (slope_open K hr) sub
  rw [cthickening_closedBall hd.le hr.1.le] at hsub
  have pos : 0 < δ+r := add_pos hd hr.1
  have u : ((δ+r : ℝ) : ℂ) ∈ closedBall (0 : ℂ) (δ+r) := by
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos]
  have lt : δ+r < 1 := by
    simpa only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos] using (hsub u).1
  exact ⟨δ+r, by linarith, lt, fun z hz => (hsub (by simpa [mem_closedBall] using hz
    : z ∈ closedBall (0 : ℂ) (δ+r))).2⟩

end ComponentAnalysis
