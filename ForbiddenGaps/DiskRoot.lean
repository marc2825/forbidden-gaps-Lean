import ForbiddenGaps.PositiveRoot
import Mathlib.Analysis.Complex.Basic

/-!
# Uniqueness on the closed disk in Paper I, Corollary 1.3(b)

On the disk of radius ρ the norm of z³L(z) is at most 1-ρ. A root therefore
lies both in that disk and in the disk centered at one of radius 1-ρ.
These two closed disks meet only at the real point ρ.
-/
namespace ComponentSeries
open Counting
variable {K : Set ℕ} {a b c n m h j t l : ℕ}

variable {r : ℝ} {z : ℂ}

/-- The complex summand at a possible isolated gap. -/
noncomputable def complexTerm (K : Set ℕ) (i : ℕ) (z : ℂ) :=
  (atom K i : ℂ) * z ^ i

/-- The complex isolated-gap sum, used inside the open unit disk. -/
noncomputable def complexL (K : Set ℕ) (z : ℂ) := ∑' i, complexTerm K i z

/-- The complex function whose level one gives the possible poles. -/
noncomputable def complexF (K : Set ℕ) (z : ℂ) := z + z ^ 3 * complexL K z

/-- Every complex summand is bounded by its value at the real radius. -/
theorem radial_term (K : Set ℕ) (i : ℕ) (le : ‖z‖ ≤ r) :
    ‖complexTerm K i z‖ ≤ realTerm K i r := by
  rw [complexTerm, realTerm, norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) le i) (Nat.cast_nonneg _)

/-- Absolute convergence at every point in the open unit disk. -/
theorem complex_abs_summable (K : Set ℕ) (hz : ‖z‖ < 1) :
    Summable (fun i => ‖complexTerm K i z‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => radial_term K i le_rfl) (real_summable K (norm_nonneg _) hz)

/-- The complex series converges in the open unit disk. -/
theorem complex_summable (K : Set ℕ) (hz : ‖z‖ < 1) :
    Summable (fun i => complexTerm K i z) :=
  (complex_abs_summable K hz).of_norm

/-- In a closed subdisk the norm of L is bounded by L of the radius. -/
theorem radial_bound (K : Set ℕ) (le : ‖z‖ ≤ r) (hr : r < 1) :
    ‖complexL K z‖ ≤ realL K r :=
  (complex_summable K (le.trans_lt hr)).hasSum.norm_le_of_bounded
    (real_summable K ((norm_nonneg _).trans le) hr).hasSum
    (fun i => radial_term K i le)

/-- Evaluation commutes with the embedding of the reals into the complex numbers. -/
theorem complexF_real (K : Set ℕ) (r : ℝ) : complexF K r = (realF K r : ℂ) := by
  simp only [complexF, complexL, complexTerm, realF, realL, realTerm, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_tsum, Complex.ofReal_natCast]

/-- The common point of two externally tangent closed disks on the real axis. -/
theorem tangent_disks (le : ‖z‖ ≤ r) (other : ‖1 - z‖ ≤ 1 - r) : z = (r : ℂ) := by
  have low := (Complex.re_le_norm (1-z)).trans other
  rw [Complex.sub_re, Complex.one_re] at low
  have e : z.re = r := le_antisymm ((Complex.re_le_norm z).trans le) (by linarith)
  have u : ‖z‖ = r := le_antisymm le (e ▸ Complex.re_le_norm z)
  have sq := Complex.sq_norm_sub_sq_re z
  rw [u, e, sub_self] at sq
  exact Complex.ext e (sq_eq_zero_iff.mp sq.symm)

/-- Any solution of f(z)=1 in the closed disk of radius ρ equals ρ. -/
theorem disk_unique (hr : r ∈ Set.Ioo 0 1) (root : r ^ 3 * realL K r = 1 - r)
    (le : ‖z‖ ≤ r) (eq : complexF K z = 1) : z = (r : ℂ) := by
  apply tangent_disks le
  have e : z ^ 3 * complexL K z = 1 - z := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact eq
  rw [← e, norm_mul, norm_pow, ← root]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) le 3) (radial_bound K le hr.2)
    (norm_nonneg _) (pow_nonneg hr.1.le 3)

/-- Paper I, Corollary 1.3(b), the real root is the sole complex solution
on its closed disk, including the entire boundary circle. -/
theorem dominant_root (iso : Iso K l) :
    ∃ ρ : ℝ, ρ ∈ Set.Ioo 0 1 ∧ ρ ^ 3 * realL K ρ = 1 - ρ ∧
      ∀ z : ℂ, ‖z‖ ≤ ρ → (complexF K z = 1 ↔ z = (ρ : ℂ)) := by
  obtain ⟨r,⟨hr,root⟩,_⟩ := positive_root iso
  refine ⟨r,hr,root,fun z le => ⟨disk_unique hr root le,?_⟩⟩
  rintro rfl
  rw [complexF_real, (root_iff K r).mpr root, Complex.ofReal_one]

end ComponentSeries
