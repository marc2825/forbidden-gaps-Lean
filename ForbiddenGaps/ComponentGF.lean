import ForbiddenGaps.SeriesBlocks
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The ordinary generating function of actual components in Paper I

All inverses used here have constant term one. Division by X in the printed
formula is a coefficient shift, with a proof that the numerator is divisible
by X. The equivalent expression using f needs no shift.
-/
namespace ComponentSeries
open Counting Finset PowerSeries
variable {K : Set ℕ} {a b c n m h j t l : ℕ}

/-- The formal geometric series is the inverse of 1-X. -/
theorem geometric_inv : G = (1 - X)⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr
  exact geometric

/-- The denominator in the progression is a unit at the origin. -/
theorem q_unit (K : Set ℕ) : constantCoeff (1 - q K) = 1 := by
  simp [q]

/-- The denominator used for singularity analysis is also a unit at zero. -/
theorem f_unit (K : Set ℕ) : constantCoeff (1 - f K) = 1 := by
  simp [f]

/-- The sum of the jam progression in closed form. -/
theorem jam_closed (K : Set ℕ) :
    jams K = X ^ 2 * L K * G ^ 4 * (1 - q K)⁻¹ := by
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (by rw [q_unit]; exact one_ne_zero)).mpr
  rw [mul_comm, jam_identity]

/-- The simplified expression used in the proof of Corollary 1.3(b). -/
theorem jam_closed_f (K : Set ℕ) :
    jams K = X ^ 2 * L K * G ^ 3 * (1 - f K)⁻¹ := by
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (by rw [f_unit]; exact one_ne_zero)).mpr
  rw [mul_comm, jam_alternative]

/-- The numerator in the printed last term has an exact factor X. -/
theorem numerator (K : Set ℕ) :
    G ^ 3 * (q K * (1 - q K)⁻¹) = X * jams K := by
  rw [jam_closed, q]
  ring

/-- Division by X on its image drops the zero coefficient. -/
noncomputable def dropX (P : PowerSeries ℚ) : PowerSeries ℚ := mk fun n => coeff (n+1) P

/-- The shift inverts multiplication by X on every series. -/
theorem dropX_mul (P : PowerSeries ℚ) : dropX (X * P) = P := by
  apply PowerSeries.ext
  intro i
  rw [dropX, coeff_mk, coeff_succ_X_mul]

/-- The last term of the printed formula is the unique formal quotient by X. -/
theorem exact_division (K : Set ℕ) :
    ∃! P : PowerSeries ℚ, X * P = G ^ 3 * (q K * (1 - q K)⁻¹) := by
  rw [numerator]
  exact ⟨jams K, rfl, fun _ e => PowerSeries.X_mul_cancel e⟩

/-- Paper I, Corollary 1.2, the generating function in the printed q form. -/
theorem generating_function (K : Set ℕ) :
    counts K = G ^ 3 + X ^ 2 * G ^ 3 * W K +
      dropX (G ^ 3 * (q K * (1 - q K)⁻¹)) := by
  rw [numerator, dropX_mul, jams, base]
  ring

/-- The full generating function with the last denominator expressed through f. -/
theorem generating_function_f (K : Set ℕ) :
    counts K = G ^ 3 + X ^ 2 * G ^ 3 * W K +
      X ^ 2 * L K * G ^ 3 * (1 - f K)⁻¹ := by
  rw [← jam_closed_f, jams, base]
  ring

/-- The coefficient theorem counts components of the graph on all admissible
words of length n, for any forbidden set omitting zero. -/
theorem corollary_1_2 (h0 : 0 ∉ K) (n : ℕ) :
    ∃ C : ℕ, Sized (LengthComponent K n) C ∧ (C : ℚ) =
      coeff n (G ^ 3 + X ^ 2 * G ^ 3 * W K + dropX (G ^ 3 * (q K * (1 - q K)⁻¹))) := by
  refine ⟨total K n, total_correct h0 n, ?_⟩
  rw [← generating_function, counts, coeff_series]

/-- The fixed-content formula in Corollary 1.2 uses the coefficients of
the very same L and G, with h represented as j+1. -/
theorem fixed_coefficients (h0 : 0 ∉ K) (ha : 1 ≤ a) (hc : 1 ≤ c) (b : ℕ) :
    ∃ N : ℕ, Sized (IsComponent K a b c) N ∧ (N : ℚ) =
      1 + (beta K b : ℚ) + ∑ j ∈ range (min a c),
        coeff b (L K ^ (j+1) * (X ^ j * G ^ (j+1+1))) := by
  refine ⟨_, count_components h0 ha hc b, ?_⟩
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sum, ← jam_series, coeff_series]

end ComponentSeries
