import ForbiddenGaps.SeriesCoefficients

/-!
# Summing over all contents in Paper I, Corollary 1.2

For a fixed degree n, the condition a+c ≤ n bounds the number of blocks.
A common upper cutoff permits the sum over blocks to move outside both
finite sums over the content.
-/
namespace ComponentSeries
open Counting Finset PowerSeries
variable {K : Set ℕ} {a b c n m h j t l : ℕ}

/-- The size-i population must contain at least h particles of its species. -/
def gate (h i : ℕ) : ℚ := if h ≤ i then 1 else 0

/-- The contribution at one content with lower bounds on both species. -/
noncomputable def term (h : ℕ) (u : ℕ → ℕ) (a b c : ℕ) : ℚ :=
  gate h a * ((u b : ℚ) * gate h c)

/-- The triangular enumeration of contents at total length n. -/
noncomputable def layer (v : ℕ → ℕ → ℕ → ℚ) (n : ℕ) :=
  ∑ i ∈ range (n+1), ∑ k ∈ range (n-i+1), v i k (n-i-k)

/-- The shifted geometric series is the indicator of a population threshold. -/
theorem coeff_gate (h i : ℕ) : coeff i (X ^ h * G) = gate h i := by
  rw [coeff_X_pow_mul', coeff_G, gate]

/-- Two independent population thresholds and an arbitrary vacancy weight
give the product of three series. -/
theorem layer_term (h n : ℕ) (u : ℕ → ℕ) :
    layer (term h u) n = coeff n ((X ^ h * G) ^ 2 * series u) := by
  rw [sq, mul_assoc, mul_comm (X ^ h * G) (series u), convolution]
  unfold layer term
  simp_rw [convolution (series u), coeff_series, coeff_gate, mul_sum]

/-- The cutoff for the number of jam blocks can be extended to any m ≥ min(a,c). -/
theorem extend_blocks (K : Set ℕ) (b : ℕ) (hm : min a c ≤ m) :
    (∑ j ∈ range (min a c), (jamCoeff K j b : ℚ)) =
    ∑ j ∈ range m, term (j+1) (jamCoeff K j) a b c := by
  calc
    _ = ∑ j ∈ range (min a c), term (j+1) (jamCoeff K j) a b c := by
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      simp [term, gate, show j+1 ≤ a by omega, show j+1 ≤ c by omega]
    _ = _ := by
      apply sum_subset (range_mono hm)
      intro j _ hj
      rw [mem_range] at hj
      by_cases e : j+1 ≤ a
      · simp [term, gate, show ¬j+1 ≤ c by omega]
      · simp [term, gate, e]

/-- Separate the main, wall, and jam contributions, including absent species. -/
theorem partition (K : Set ℕ) (b : ℕ) (hm : min a c ≤ m) :
    (number K a b c : ℚ) = term 0 (fun _ => 1) a b c + term 1 (beta K) a b c +
      ∑ j ∈ range m, term (j+1) (jamCoeff K j) a b c := by
  rw [← extend_blocks K b hm, number]
  by_cases e : a*c = 0
  · rw [if_pos e]
    rcases Nat.mul_eq_zero.mp e with rfl|rfl <;> simp [term, gate]
  · have nz := mt Nat.mul_eq_zero.mpr e
    rw [if_neg e]
    simp [term, gate, show 1 ≤ a by omega, show 1 ≤ c by omega, Nat.cast_sum]

/-- Linear combinations pass through the triangular content enumeration. -/
theorem layer_add (u v : ℕ → ℕ → ℕ → ℚ) (n : ℕ) :
    layer (fun i k t => u i k t + v i k t) n = layer u n + layer v n := by
  simp only [layer, sum_add_distrib]

/-- A common finite cutoff allows block counts to be summed last. -/
theorem layer_sum (v : ℕ → ℕ → ℕ → ℕ → ℚ) (m n : ℕ) :
    layer (fun i k t => ∑ j ∈ range m, v j i k t) n =
      ∑ j ∈ range m, layer (v j) n := by
  induction m with
  | zero => simp [layer]
  | succ m ih =>
    simp only [sum_range_succ]
    rw [layer_add, ih]

/-- For n ≤ m, the exact count can use the same m in every content. -/
theorem total_layers (K : Set ℕ) (hn : n ≤ m) :
    (total K n : ℚ) =
      layer (term 0 (fun _ => 1)) n + layer (term 1 (beta K)) n +
        ∑ j ∈ range m, layer (term (j+1) (jamCoeff K j)) n := by
  rw [← layer_sum (fun j => term (j+1) (jamCoeff K j)), ← layer_add, ← layer_add]
  unfold total layer
  simp only [Nat.cast_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  apply sum_congr rfl
  intro k _
  exact partition K k (by omega)

end ComponentSeries
