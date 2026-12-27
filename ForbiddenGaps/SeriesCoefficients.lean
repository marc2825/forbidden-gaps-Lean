import ForbiddenGaps.LengthCount
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Ring

/-!
# Coefficient extraction for Paper I, Corollary 1.2

All products are taken in the ring of formal power series over the rationals.
The coefficient computations below are finite, even for infinite gap sets.
-/
namespace ComponentSeries
open Counting Finset PowerSeries
variable {K : Set ℕ} {a b c n m h j t l : ℕ}

/-- Embed a sequence of counts into the formal power series ring. -/
noncomputable def series (u : ℕ → ℕ) : PowerSeries ℚ := mk fun i => (u i : ℚ)

/-- The series for one unrestricted nonnegative parameter. -/
noncomputable def G : PowerSeries ℚ := mk 1

/-- The series L for the positive isolated allowed gaps. -/
noncomputable def L (K : Set ℕ) := series (atom K)

/-- A coefficient of the series of positive nonsingleton band minima. -/
noncomputable def wallAtom (K : Set ℕ) (i : ℕ) : ℕ := by
  classical
  exact if Start K i then 1 else 0

/-- Each nonsingleton band missing zero contributes a monomial at its minimum. -/
noncomputable def W (K : Set ℕ) := series (wallAtom K)

/-- The coefficient embedding preserves each count exactly. -/
theorem coeff_series (u : ℕ → ℕ) (n : ℕ) : coeff n (series u) = (u n : ℚ) :=
  coeff_mk n _

/-- A Cauchy product written with the left index ranging from zero to n. -/
theorem convolution (P R : PowerSeries ℚ) (n : ℕ) :
    coeff n (P * R) = ∑ i ∈ range (n+1), coeff i P * coeff (n-i) R := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i t => coeff i P * coeff t R)]

/-- The coefficients of the geometric series are all one. -/
theorem coeff_G (n : ℕ) : coeff n G = 1 := by
  rw [G, coeff_mk, Pi.one_apply]

/-- The factor G cancels 1-X exactly in the formal power series ring. -/
theorem geometric : G * (1 - X) = 1 := mk_one_mul_one_sub_eq_one ℚ

/-- A power of L records the ordered list of isolated gap values. -/
theorem coeff_L_pow (K : Set ℕ) (h t : ℕ) :
    coeff t (L K ^ h) = (ellCoeff K h t : ℚ) := by
  induction h generalizing t with
  | zero => simp [ellCoeff, coeff_one]
  | succ h ih =>
    rw [pow_succ', convolution, ellCoeff, Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [Nat.cast_mul, ih, L, coeff_series]

/-- After t vacancies have been allocated, the mandatory j separators and
the j+2 free slots have exactly the residual count from the key enumeration. -/
theorem coeff_slots (ht : t ≤ b) (j : ℕ) :
    coeff (b-t) (X ^ j * G ^ (j+1+1)) = (tailCount (j+1) b (t+j) : ℚ) := by
  rw [coeff_X_pow_mul', G, mk_one_pow_eq_mk_choose_add, coeff_mk, tailCount]
  by_cases e : t+j ≤ b
  · rw [if_pos (by omega), if_pos e, show j+1+(b-t-j) = b-(t+j)+(j+1) by omega]
  · rw [if_neg (by omega), if_neg e, Nat.cast_zero]

/-- The generating function for jams with j+1 blocks, graded by vacancies. -/
theorem jam_series (K : Set ℕ) (j : ℕ) :
    series (jamCoeff K j) = L K ^ (j+1) * (X ^ j * G ^ (j+1+1)) := by
  apply PowerSeries.ext
  intro b
  rw [coeff_series, jamCoeff, Nat.cast_sum, convolution]
  apply sum_congr rfl
  intro t ht
  rw [coeff_L_pow, coeff_slots (Nat.le_of_lt_succ (mem_range.mp ht)), Nat.cast_mul]

/-- The wall count is the partial sum of the coefficients of W. -/
theorem wall_series (K : Set ℕ) : series (beta K) = W K * G := by
  classical
  apply PowerSeries.ext
  intro b
  rw [coeff_series, beta, Finset.card_filter, Nat.cast_sum, convolution]
  apply sum_congr rfl
  intro i _
  rw [coeff_G, mul_one, W, coeff_series, wallAtom]

end ComponentSeries
