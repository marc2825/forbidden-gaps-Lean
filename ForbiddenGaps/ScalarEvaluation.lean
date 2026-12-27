import ForbiddenGaps.SeriesBlocks
import Mathlib.Data.Rat.BigOperators
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Evaluation of counting series in Paper I, Corollary 1.3(b)

An evaluation includes convergence. We use the Cauchy product theorem only
for series that have been proved to converge absolutely.
-/
namespace ComponentAnalysis
open Counting ComponentSeries
open scoped Topology NNReal ENNReal
variable {K : Set ℕ} {n l : ℕ} {z : ℂ} {r R : ℝ}

open PowerSeries Finset

/-- Evaluation of a rational formal power series at a complex point. -/
def Evaluates (z : ℂ) (P : PowerSeries ℚ) (u : ℂ) :=
  HasSum (fun n => ((coeff n P : ℚ) : ℂ) * z ^ n) u

variable {P Q : PowerSeries ℚ} {u v : ℂ}

/-- A series has at most one sum at a given point. -/
theorem Evaluates.unique (hp : Evaluates z P u) (hq : Evaluates z P v) : u = v :=
  HasSum.unique hp hq

/-- Evaluation is compatible with addition. -/
theorem Evaluates.add (hp : Evaluates z P u) (hq : Evaluates z Q v) :
    Evaluates z (P+Q) (u+v) := by
  unfold Evaluates at *
  simpa only [map_add, Rat.cast_add, add_mul] using hp.add hq

/-- Evaluation is compatible with subtraction. -/
theorem Evaluates.sub (hp : Evaluates z P u) (hq : Evaluates z Q v) :
    Evaluates z (P-Q) (u-v) := by
  unfold Evaluates at *
  simpa only [map_sub, Rat.cast_sub, sub_mul] using hp.sub hq

/-- Evaluation of a coefficient product amounts to a finite convolution
of the two evaluated sequences at that degree. -/
theorem convolution_term (P Q : PowerSeries ℚ) (z : ℂ) (n : ℕ) :
    ((coeff n (P * Q) : ℚ) : ℂ) * z ^ n =
      ∑ i ∈ range (n+1), (((coeff i P : ℚ) : ℂ) * z ^ i) *
        (((coeff (n-i) Q : ℚ) : ℂ) * z ^ (n-i)) := by
  rw [convolution, Rat.cast_sum, Finset.sum_mul]
  refine sum_congr rfl ?_
  intro i hi
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Rat.cast_mul, mul_mul_mul_comm ((coeff i P : ℚ) : ℂ) (z ^ i),
    ← pow_add, Nat.add_sub_of_le le]

/-- The Cauchy product of the two convergent complex series evaluates
the formal product. The finite-dimensional norm criterion supplies absolute convergence. -/
theorem Evaluates.mul (hp : Evaluates z P u) (hq : Evaluates z Q v) :
    Evaluates z (P*Q) (u*v) := by
  unfold Evaluates at *
  have h := hasSum_sum_range_mul_of_summable_norm hp.summable.norm hq.summable.norm
  rw [hp.tsum_eq, hq.tsum_eq] at h
  simp_rw [convolution_term]
  exact h

/-- The multiplicative identity evaluates to one, including at zero. -/
theorem eval_one (z : ℂ) : Evaluates z 1 1 := by
  unfold Evaluates
  convert hasSum_single (α := ℂ) 0 _ using 1
  · simp
  · intro b hb
    simp [coeff_one, hb]

/-- Evaluation respects all natural powers. -/
theorem Evaluates.pow (hp : Evaluates z P u) (n : ℕ) :
    Evaluates z (P ^ n) (u ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using eval_one z
  | succ n ih => simpa only [pow_succ] using ih.mul hp

/-- The indeterminate evaluates to the argument. -/
theorem eval_X (z : ℂ) : Evaluates z X z := by
  unfold Evaluates
  convert hasSum_single (α := ℂ) 1 _ using 1
  · simp
  · intro b hb
    simp [coeff_X, hb]

/-- The rational counting series evaluates exactly when its sequence
of natural counts has the indicated complex power sum. -/
theorem eval_series (a : ℕ → ℕ) (z u : ℂ) :
    Evaluates z (series a) u ↔ HasSum (fun i => (a i : ℂ) * z ^ i) u := by
  simp only [Evaluates, coeff_series, Rat.cast_natCast]

end ComponentAnalysis
