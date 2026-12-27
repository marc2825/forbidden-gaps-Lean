import ForbiddenGaps.SeriesBlocks

/-!
# Coefficient recurrence for Paper I, Corollary 1.3(b)

The recurrence is useful for computing the jam contribution from low
degrees. No assumptions about convergence enter the argument.
-/
namespace ComponentSeries
open Counting Finset PowerSeries
variable {K : Set ℕ} {a b c n m h j t l : ℕ}

/-- The set S* in the remark after Corollary 1.3, including the zero gap. -/
def shiftSet (K : Set ℕ) : Set ℕ := {s | s = 0 ∨ ∃ i, Iso K i ∧ s = i+2}

/-- The monomials of f have coefficient one at exactly the return lengths s+1. -/
theorem coeff_f (K : Set ℕ) (n : ℕ) :
    coeff n (f K) = (if n = 1 then 1 else 0) +
      (if 3 ≤ n then (atom K (n-3) : ℚ) else 0) := by
  rw [f, map_add, coeff_X, coeff_X_pow_mul', L, coeff_series]

/-- The coefficient at zero vanishes. -/
theorem f_zero (K : Set ℕ) : coeff 0 (f K) = 0 := by
  simp [coeff_f]

/-- The support of f in positive degrees is S* shifted by one, with no multiplicity. -/
theorem f_support (K : Set ℕ) (s : ℕ) [Decidable (s ∈ shiftSet K)] :
    coeff (s+1) (f K) = if s ∈ shiftSet K then 1 else 0 := by
  classical
  rw [coeff_f]
  by_cases e : s = 0
  · subst s
    simp [shiftSet]
  rw [if_neg (show s+1 ≠ 1 by omega), zero_add]
  by_cases t : 3 ≤ s+1
  · have u : s ∈ shiftSet K ↔ Iso K (s+1-3) := by
      constructor
      · rintro (rfl | ⟨i,p,q⟩)
        · omega
        · rwa [show s+1-3 = i by omega]
      · exact fun p => .inr ⟨_,p,by omega⟩
    rw [if_pos t, atom]
    by_cases h : s ∈ shiftSet K
    · rw [if_pos h, if_pos (u.mp h), Nat.cast_one]
    · rw [if_neg h, if_neg (mt u.mpr h), Nat.cast_zero]
  · have no : s ∉ shiftSet K := by
      rintro (rfl | ⟨i,_,q⟩) <;> omega
    rw [if_neg t, if_neg no]

/-- Each coefficient is either zero or one, including for infinite K. -/
theorem f_binary (K : Set ℕ) (n : ℕ) : coeff n (f K) = 0 ∨ coeff n (f K) = 1 := by
  classical
  cases n with
  | zero => exact .inl (f_zero K)
  | succ n => rw [f_support]; split <;> simp

/-- The jam series satisfies the renewal equation with a nonzero input
whenever a positive isolated gap is available. -/
theorem renewal (K : Set ℕ) :
    jams K = X ^ 2 * L K * G ^ 3 + f K * jams K := by
  have e := jam_alternative K
  rw [sub_mul, one_mul] at e
  exact sub_eq_iff_eq_add.mp e

/-- No jam contributes to the empty word. -/
theorem jams_zero (K : Set ℕ) : coeff 0 (jams K) = 0 := by
  have e := truncation K (n := 0) (m := 0) le_rfl
  simpa using e

/-- An exact forward recurrence using only earlier jam counts. -/
theorem jam_recurrence (K : Set ℕ) (n : ℕ) :
    coeff (n+1) (jams K) =
      coeff (n+1) (X ^ 2 * L K * G ^ 3) + coeff n (jams K) +
      (if 2 ≤ n then ∑ i ∈ range (n-2+1),
        (atom K i : ℚ) * coeff (n-2-i) (jams K) else 0) := by
  have e := congrArg (coeff (R := ℚ) (n+1)) (renewal K)
  rw [map_add, f, add_mul, map_add, coeff_succ_X_mul, ← add_assoc,
    mul_assoc (X ^ 3), coeff_X_pow_mul', show n+1-3 = n-2 by omega,
    convolution (L K) (jams K), L] at e
  simp only [coeff_series, show 3 ≤ n+1 ↔ 2 ≤ n by omega] at e
  exact e

end ComponentSeries
