import ForbiddenGaps.SeriesContents

/-!
# The geometric progression of jam contributions in Paper I, Corollary 1.2

The j-th term has j+1 blocks. Each extra block forces one more particle of
each species, one separator, a new isolated gap, and a free vacancy count.
-/
namespace ComponentSeries
open Counting Finset PowerSeries
variable {K : Set ℕ} {a b c n m h j t l : ℕ}

/-- The contribution of the main component and all wall components. -/
noncomputable def base (K : Set ℕ) := G ^ 3 + X ^ 2 * G ^ 3 * W K

/-- The contribution of all jams with j+1 blocks. -/
noncomputable def block (K : Set ℕ) (j : ℕ) :=
  (X ^ (j+1) * G) ^ 2 * series (jamCoeff K j)

/-- The ratio q in the generating function. -/
noncomputable def q (K : Set ℕ) := X ^ 3 * L K * G

/-- The series f used for the alternative denominator in Corollary 1.3(b). -/
noncomputable def f (K : Set ℕ) := X + X ^ 3 * L K

/-- All components, enumerated by total length. -/
noncomputable def counts (K : Set ℕ) := series (total K)

/-- The jam contribution, defined by removing the main and wall terms. -/
noncomputable def jams (K : Set ℕ) := counts K - base K

/-- The main component contributes once for every content. -/
theorem main_layer (n : ℕ) :
    layer (term 0 (fun _ => 1)) n = coeff n (G ^ 3) := by
  rw [layer_term, show series (fun _ => 1) = G by
    apply PowerSeries.ext
    intro i
    rw [coeff_series, coeff_G, Nat.cast_one]]
  simp only [pow_zero, one_mul, pow_succ G 2]

/-- A wall has both species present and a budget at least its minimum gap. -/
theorem wall_layer (K : Set ℕ) (n : ℕ) :
    layer (term 1 (beta K)) n = coeff n (X ^ 2 * G ^ 3 * W K) := by
  rw [layer_term, wall_series]
  congr 1
  ring

/-- Coefficients up to m are exact with at most m jam blocks. -/
theorem truncation (K : Set ℕ) (hn : n ≤ m) :
    coeff n (jams K) = coeff n (∑ j ∈ range m, block K j) := by
  rw [jams, counts, base, map_sub, map_add, coeff_series, total_layers K hn,
    main_layer, wall_layer, add_sub_cancel_left, map_sum]
  apply sum_congr rfl
  intro j _
  exact layer_term _ _ _

/-- One jam block has two required particles and four free parameters. -/
theorem block_zero (K : Set ℕ) : block K 0 = X ^ 2 * L K * G ^ 4 := by
  rw [block, jam_series]
  ring

/-- Adding one block multiplies the series by q. -/
theorem block_succ (K : Set ℕ) (j : ℕ) :
    block K (j+1) = q K * block K j := by
  simp only [block, jam_series, q, pow_succ]
  ring

/-- The sum of the first m terms telescopes after multiplication by 1-q. -/
theorem telescope (K : Set ℕ) (m : ℕ) :
    (1 - q K) * (∑ j ∈ range m, block K j) = block K 0 - block K m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih, block_succ]
    ring

/-- A jam with n+1 blocks cannot occur at length n. -/
theorem block_late (K : Set ℕ) (n : ℕ) : coeff n (block K n) = 0 := by
  rw [block, sq, mul_assoc, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]

/-- Left multiplication through degree n only uses coefficients through n. -/
theorem product_local {P R : PowerSeries ℚ} (A : PowerSeries ℚ)
    (eq : ∀ i ≤ n, coeff i P = coeff i R) :
    coeff n (A * P) = coeff n (A * R) := by
  rw [convolution, convolution]
  apply sum_congr rfl
  intro i _
  rw [eq (n-i) (Nat.sub_le _ _)]

/-- Coefficientwise telescoping establishes the full jam identity. -/
theorem jam_identity (K : Set ℕ) : (1 - q K) * jams K = X ^ 2 * L K * G ^ 4 := by
  apply PowerSeries.ext
  intro n
  rw [product_local (1 - q K) (fun i hi => truncation K (m := n) hi),
    telescope, map_sub, block_late, sub_zero, block_zero]

/-- The substitution f = X + X³L clears the geometric denominator of q. -/
theorem factor (K : Set ℕ) : (1 - X) * (1 - q K) = 1 - f K := by
  rw [q, f, mul_sub, mul_one, mul_comm (1 - X) (X ^ 3 * L K * G),
    mul_assoc (X ^ 3 * L K), geometric, mul_one]
  ring

/-- The denominator 1-f gives the alternative jam identity in Corollary 1.3(b). -/
theorem jam_alternative (K : Set ℕ) :
    (1 - f K) * jams K = X ^ 2 * L K * G ^ 3 := by
  rw [← factor, mul_assoc, jam_identity, mul_comm (1 - X), pow_succ G 3,
    ← mul_assoc, mul_assoc _ G (1 - X), geometric, mul_one]

end ComponentSeries
