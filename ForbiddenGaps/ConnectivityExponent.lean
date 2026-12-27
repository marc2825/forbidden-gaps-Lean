import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choosing an integer layer in full Paper I, Proposition 1.5

The real exponent is kept exactly as in the paper. Only the choice
of layer uses a floor. The case of total length zero needs no bound on δ.
-/
namespace PaperI
variable {a b c n j M E : ℕ} {δ : ℝ}

/-- The square of the exponent per letter is the cube of the density. -/
theorem exponent_square (d : 0 < δ) :
    (δ ^ ((3:ℝ)/2))^2 = δ^3 := by
  rw [← Real.rpow_mul_natCast d.le]
  norm_num

/-- The selected integer layer satisfies the two size constraints and
the cubic inequality used by the finite comparison. -/
theorem select_layer (d : 0 < δ) (nt : a+b+c = n)
    (ha : δ*n ≤ (a : ℝ)) (hc : δ*n ≤ (c : ℝ)) :
    ∃ j : ℕ, j ≤ min a c ∧ 4*n*(j*j) ≤ a*c*(a+c-j) ∧
      δ ^ ((3:ℝ)/2) * n ≤ 2*((j:ℝ)+1) := by
  by_cases zero : n = 0
  · exact ⟨0,Nat.zero_le _,by simp [zero],by simp [zero]⟩
  have pos : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have bound : δ ≤ 1 := by
    apply le_of_mul_le_mul_right _ pos
    rw [one_mul]
    exact ha.trans (Nat.cast_le.mpr (by omega))
  let t := δ ^ ((3:ℝ)/2) * n
  have tpos : 0 ≤ t := mul_nonneg (Real.rpow_nonneg d.le _) pos.le
  have upper : t ≤ δ*n := by
    have q := Real.rpow_le_rpow_of_exponent_ge d bound (show (1:ℝ) ≤ 3/2 by norm_num)
    rw [Real.rpow_one] at q
    exact mul_le_mul_of_nonneg_right q pos.le
  let j := ⌊t/2⌋₊
  have fl : (j:ℝ) ≤ t/2 := Nat.floor_le (by linarith)
  have fu : t/2 < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have small : (j:ℝ) ≤ δ*n := by linarith
  have ja : j ≤ a := Nat.cast_le.mp (small.trans ha)
  have jc : j ≤ c := Nat.cast_le.mp (small.trans hc)
  refine ⟨j,le_min ja jc,?_,show t ≤ 2*((j:ℝ)+1) by linarith⟩
  have extra : δ*n ≤ ((a+c-j:ℕ) : ℝ) :=
    ha.trans (Nat.cast_le.mpr (by omega))
  have nn := mul_nonneg d.le pos.le
  have sq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2*j)
    (show 2*(j:ℝ) ≤ t by linarith) 2
  have identity : t^2 = δ^3 * (n:ℝ)^2 := by unfold t; rw [mul_pow,exponent_square d]
  have result : 4*(n:ℝ)*(j*j:ℝ) ≤ (a:ℝ)*c*((a+c-j:ℕ):ℝ) := by
    calc
      _ = (2*(j:ℝ))^2*n := by ring
      _ ≤ t^2*n := mul_le_mul_of_nonneg_right sq pos.le
      _ = (δ*n)*(δ*n)*(δ*n) := by rw [identity]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul ha hc nn (Nat.cast_nonneg _)) extra nn (by positivity)
  exact_mod_cast result

/-- Rounding the exponent costs a factor less than four. The factor
two in the final answer also uses the minority bound 2 min(a,c) ≤ n. -/
theorem round_gain {t : ℝ} (bound : t ≤ 2*((j:ℝ)+1))
    (h : 2 * 4^j * E ≤ n * M) :
    (E:ℝ) ≤ 2*n*(2:ℝ)^(-t)*M := by
  have cast : 2 * (4:ℝ)^j * E ≤ (n:ℝ)*M := by exact_mod_cast h
  have hpow : (2:ℝ)^t ≤ 4*4^j := by
    calc
      _ ≤ (2:ℝ)^(2*((j:ℝ)+1)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) bound
      _ = 4*4^j := by
        rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_two,
          show (j:ℝ)+1 = ((j+1:ℕ):ℝ) by simp,Real.rpow_natCast,pow_succ]
        norm_num
        ring
  have pos := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) t
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    show 2*(n:ℝ) * ((2:ℝ)^t)⁻¹ * M = (2*n*M) / (2:ℝ)^t by rw [div_eq_mul_inv]; ring]
  apply (le_div_iff₀ pos).mpr
  calc
    _ ≤ (E:ℝ) * (4*4^j) := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ = 2*(2 * (4:ℝ)^j * E) := by ring
    _ ≤ 2*((n:ℝ)*M) := mul_le_mul_of_nonneg_left cast (by norm_num)
    _ = _ := by ring

end PaperI
