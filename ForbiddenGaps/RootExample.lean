import ForbiddenGaps.PositiveRoot
import Mathlib.Tactic.NormNum

/-!
# The numerical example following Paper I, Corollary 1.3

Exact rational inequalities certify the displayed four-decimal value.
No floating-point values are used in the proof.
-/
namespace ComponentSeries
open Counting
variable {K : Set ℕ} {a b c n m h j t l : ℕ}

/-- The forbidden set in the running example. -/
def twoFour : Set ℕ := {2,4}

/-- Three is the only positive isolated value when 2 and 4 are forbidden. -/
theorem iso_twoFour (i : ℕ) : Iso twoFour i ↔ i = 3 := by
  simp [Iso, Compartments.Isolated, twoFour]
  omega

/-- The real sum reduces to one monomial at the isolated gap 3. -/
theorem realL_twoFour (x : ℝ) : realL twoFour x = x ^ 3 := by
  rw [realL, tsum_eq_single 3]
  · rw [realTerm,atom,if_pos ((iso_twoFour 3).mpr rfl),Nat.cast_one,one_mul]
  · intro i hi
    rw [realTerm,atom,if_neg (mt (iso_twoFour i).mp hi),Nat.cast_zero,zero_mul]

/-- The resulting polynomial in the root equation is x+x^6. -/
theorem realF_twoFour (x : ℝ) : realF twoFour x = x + x ^ 6 := by
  rw [realF,realL_twoFour,← pow_add]

/-- Rational endpoints strictly enclose the positive root. -/
theorem root_interval {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (eq : realF twoFour r = 1) :
    7780895 / 10000000 < r ∧ r < 7780896 / 10000000 := by
  have m := (realF_strict twoFour).monotoneOn
  have u : r ∈ Set.Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  constructor
  · by_contra! le
    have e := m u (show (7780895 / 10000000 : ℝ) ∈ Set.Ico 0 1 from
      ⟨by norm_num, by norm_num⟩) le
    rw [eq,realF_twoFour] at e
    norm_num at e
  · by_contra! le
    have e := m (show (7780896 / 10000000 : ℝ) ∈ Set.Ico 0 1 from
      ⟨by norm_num, by norm_num⟩) u le
    rw [eq,realF_twoFour] at e
    norm_num at e

/-- The reciprocal root rounds to 1.2852, as stated after Corollary 1.3. -/
theorem reciprocal_interval :
    ∃ r : ℝ, r ∈ Set.Ioo 0 1 ∧ realF twoFour r = 1 ∧
      1285199 / 1000000 < r⁻¹ ∧ r⁻¹ < 1285200 / 1000000 := by
  obtain ⟨r,hr,e⟩ := root_exists ((iso_twoFour 3).mpr rfl)
  obtain ⟨lo,hi⟩ := root_interval hr e
  refine ⟨r,hr,e,?_⟩
  rw [← one_div, lt_div_iff₀ hr.1, div_lt_iff₀ hr.1]
  constructor <;> linarith

end ComponentSeries
