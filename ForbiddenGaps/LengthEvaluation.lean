import ForbiddenGaps.WeightFunctions
import ForbiddenGaps.ExponentialBounds

/-!
# An analytic identity near the origin in Paper I, Corollary 1.3(b)

The formal identity with its denominator cleared can be evaluated using
only the elementary bound by all words. The interval of convergence used
for this step need not reach the dominant root.
-/
namespace ComponentAnalysis
open Counting ComponentSeries
open scoped Topology NNReal ENNReal
variable {K : Set ℕ} {n l : ℕ} {z : ℂ} {r R : ℝ}

/-- The generating function of the main component and the wall components. -/
noncomputable def regular (K : Set ℕ) (z : ℂ) :=
  ((1-z)⁻¹)^3 + z^2 * ((1-z)⁻¹)^3 * value (wallAtom K) z

/-- The numerator of the jam term with denominator 1-f. -/
noncomputable def numerator (K : Set ℕ) (z : ℂ) :=
  z^2 * complexL K z * ((1-z)⁻¹)^3

/-- The ordinary generating function formed from the total component counts. -/
noncomputable def generating (K : Set ℕ) := value (total K)

/-- The factor 1-z never vanishes in the unit disk. -/
theorem one_sub_ne (hz : ‖z‖ < 1) : 1-z ≠ 0 := by
  intro e
  have : z = 1 := (sub_eq_zero.mp e).symm
  simp [this] at hz

/-- Holomorphy of the non-jam part. -/
theorem diff_regular (K : Set ℕ) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (regular K) z := by
  have g : DifferentiableAt ℂ (fun w : ℂ => ((1-w)⁻¹)^3) z :=
    (((differentiableAt_const _).sub differentiableAt_id).inv (one_sub_ne hz)).pow _
  exact g.add (((differentiableAt_id.pow 2).mul g).mul (diff_value (wallAtom_le K) hz))

/-- Holomorphy of the jam numerator. -/
theorem diff_numerator (K : Set ℕ) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (numerator K) z :=
  ((differentiableAt_id.pow 2).mul (diff_L K hz)).mul
    ((((differentiableAt_const _).sub differentiableAt_id).inv (one_sub_ne hz)).pow 3)

/-- The two terms of the formal base evaluate to their analytic expressions. -/
theorem eval_base (K : Set ℕ) (hz : ‖z‖ < 1) : Evaluates z (base K) (regular K z) :=
  ((eval_G hz).pow 3).add ((((eval_X z).pow 2).mul ((eval_G hz).pow 3)).mul
    (indicator_eval (wallAtom_le K) hz))

/-- The total series converges at least for 3|z| < 1 by the injection bound. -/
theorem eval_counts (h0 : 0 ∉ K) (hz : 3 * ‖z‖ < 1) :
    Evaluates z (counts K) (generating K z) := by
  rw [counts, eval_series]
  apply Summable.hasSum
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one
    (mul_nonneg (by norm_num) (norm_nonneg _)) hz)
  intro i
  rw [norm_mul, Complex.norm_natCast, norm_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ContentGrowth.total_upper h0 i)
    (pow_nonneg (norm_nonneg _) i)

/-- The exact analytic equation near zero follows by evaluating the
already proved formal identity for jams, without assuming analytic continuation. -/
theorem cleared_identity (h0 : 0 ∉ K) (hz : 3 * ‖z‖ < 1) :
    (1 - complexF K z) * (generating K z - regular K z) = numerator K z := by
  have u : ‖z‖ < 1 := by linarith
  have h := ((eval_one z).sub (eval_f K u)).mul
    ((eval_counts h0 hz).sub (eval_base K u))
  rw [← jams, jam_alternative] at h
  exact h.unique ((((eval_X z).pow 2).mul (indicator_eval (atom_le K) u)).mul
    ((eval_G u).pow 3))

end ComponentAnalysis
