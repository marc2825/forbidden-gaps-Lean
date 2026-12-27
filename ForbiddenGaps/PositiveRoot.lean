import ForbiddenGaps.RealGapSeries

/-!
# The positive root in Paper I, Corollary 1.3(b)

A single monomial supplies a compact interval across which f crosses one.
The proof does not require the sum at x = 1 to be finite.
-/
namespace ComponentSeries
open Counting
variable {K : Set ℕ} {a b c n m h j t l : ℕ}

variable {x y r : ℝ}

/-- For every possible gap l the single-monomial equation has a solution
strictly between zero and one. -/
theorem one_gap_root (l : ℕ) : ∃ r : ℝ, r ∈ Set.Ioo 0 1 ∧ r + r ^ (l+3) = 1 := by
  let g : ℝ → ℝ := fun t => t + t ^ (l+3)
  have cont : Continuous g := continuous_id.add (continuous_id.pow _)
  have lo : g 0 = 0 := by simp [g]
  have hi : g 1 = 2 := by simp [g]; norm_num
  have inRange : (1 : ℝ) ∈ Set.Icc (g 0) (g 1) := by rw [lo, hi]; exact ⟨zero_le_one,by norm_num⟩
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) cont.continuousOn inRange
  have pos : 0 < r := lt_of_le_of_ne hr.1 (by intro h; rw [← h,lo] at e; norm_num at e)
  have lt : r < 1 := lt_of_le_of_ne hr.2 (by intro h; rw [h,hi] at e; norm_num at e)
  exact ⟨r,⟨pos,lt⟩,e⟩

/-- A single monomial provides an upper endpoint for the root search. -/
theorem bracket (iso : Iso K l) :
    ∃ r : ℝ, r ∈ Set.Ioo 0 1 ∧ 1 ≤ realF K r := by
  obtain ⟨r,hr,e⟩ := one_gap_root l
  refine ⟨r,hr,?_⟩
  calc
    1 = r + r ^ 3 * r ^ l := by rw [← pow_add, Nat.add_comm 3 l, e]
    _ ≤ realF K r := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (monomial_le iso hr.1.le hr.2) (pow_nonneg hr.1.le _))

/-- Continuity on the compact bracket gives an interior solution. -/
theorem root_exists (iso : Iso K l) :
    ∃ ρ : ℝ, ρ ∈ Set.Ioo 0 1 ∧ realF K ρ = 1 := by
  obtain ⟨r,hr,le⟩ := bracket iso
  have hs := realF_continuous K hr.1.le hr.2
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc hr.1.le hs
    (show (1 : ℝ) ∈ Set.Icc (realF K 0) (realF K r) from ⟨by rw [realF_zero]; exact zero_le_one,le⟩)
  have pos : 0 < x := lt_of_le_of_ne hx.1 (by
    intro h
    rw [← h,realF_zero] at e
    exact zero_ne_one e)
  exact ⟨x,⟨pos,hx.2.trans_lt hr.2⟩,e⟩

/-- The root equation from the statement and f(x)=1 are equivalent. -/
theorem root_iff (K : Set ℕ) (x : ℝ) :
    realF K x = 1 ↔ x ^ 3 * realL K x = 1 - x := by
  rw [realF, eq_sub_iff_add_eq, add_comm]

/-- Paper I, Corollary 1.3(b), existence and uniqueness of the root for an
arbitrary forbidden set with at least one positive isolated allowed value. -/
theorem positive_root (iso : Iso K l) :
    ∃! ρ : ℝ, ρ ∈ Set.Ioo 0 1 ∧ ρ ^ 3 * realL K ρ = 1 - ρ := by
  obtain ⟨r,hr,e⟩ := root_exists iso
  refine ⟨r,⟨hr,(root_iff K r).mp e⟩,?_⟩
  rintro x ⟨hx,u⟩
  exact (realF_strict K).injOn (show x ∈ Set.Ico (0:ℝ) 1 from ⟨hx.1.le,hx.2⟩)
    ⟨hr.1.le,hr.2⟩ (((root_iff K x).mpr u).trans e.symm)

end ComponentSeries
