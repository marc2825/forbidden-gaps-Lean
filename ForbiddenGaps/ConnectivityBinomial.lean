import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binomial estimates for full Proposition 1.5 of Paper I

All cancellations are in the natural numbers. The zero layer is
treated separately, so no expression involves division by zero.
-/
namespace PaperI
variable {a b c n j s : ℕ}

/-- Each falling factor gives at least the initial ratio n/j,
expressed without fractions and valid also at j=0. -/
theorem falling (h : j ≤ n) (k : s ≤ j) :
    n^s * j.descFactorial s ≤ j^s * n.descFactorial s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have step : n * (j-s) ≤ j * (n-s) := by
      have e : n * (j-s) + n*s = n*j := by
        rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
      have f : j * (n-s) + j*s = j*n := by
        rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
      rw [Nat.mul_comm j n] at f
      have := Nat.mul_le_mul_right s h
      omega
    rw [pow_succ,pow_succ,Nat.descFactorial_succ,Nat.descFactorial_succ]
    convert Nat.mul_le_mul (ih (by omega)) step using 1 <;> ring

/-- The power lower bound on the binomial coefficient with a
cleared denominator, including the vacuous zeroth power. -/
theorem choose_lower (h : j ≤ n) : n^j ≤ j^j * n.choose j := by
  have e := falling h (le_refl j)
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.choose_self,mul_one,mul_comm j.factorial (n.choose j),← mul_assoc] at e
  exact Nat.le_of_mul_le_mul_right e (Nat.factorial_pos j)

/-- The change in the number of vacancy placements after removing j slots.
At the i-th step at least n-b-j particle positions remain. -/
theorem remove_slots (h : b+j ≤ n) :
    (n-b-j)^j * n.choose b ≤ n^j * (n-j).choose b := by
  suffices ∀ i ≤ j, (n-b-j)^i * n.choose b ≤ n^i * (n-i).choose b from this j le_rfl
  intro i k
  induction i with
  | zero => simp
  | succ i ih =>
    have step : (n-b-j) * (n-i).choose b ≤ n * (n-(i+1)).choose b := by
      have e := Nat.choose_mul_succ_eq (n-(i+1)) b
      rw [show n-(i+1)+1 = n-i by omega] at e
      rw [mul_comm (n-b-j),mul_comm n]
      exact (Nat.mul_le_mul_left _ (show n-b-j ≤ n-i-b by omega)).trans
        (e.ge.trans (Nat.mul_le_mul_left _ (by omega)))
    rw [pow_succ,pow_succ]
    calc
      _ = (n-b-j) * ((n-b-j)^i * n.choose b) := by ring
      _ ≤ (n-b-j) * (n^i * (n-i).choose b) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = n^i * ((n-b-j) * (n-i).choose b) := by ring
      _ ≤ n^i * (n * (n-(i+1)).choose b) := Nat.mul_le_mul_left _ step
      _ = _ := by ring

/-- A layer satisfying the cubic test has at least 4^j times the
cardinality of the unrestricted gap simplex. -/
theorem layer_gain (ha : j ≤ a) (hc : j ≤ c) (hb : b+j ≤ n)
    (test : 4*n*(j*j) ≤ a*c*(n-b-j)) :
    4^j * n.choose b ≤ a.choose j * c.choose j * (n-j).choose b := by
  by_cases hz : j = 0
  · simp [hz]
  have pos : 0 < (n*(j*j))^j :=
    Nat.pow_pos (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
  apply Nat.le_of_mul_le_mul_left _ pos
  have t := Nat.pow_le_pow_left test j
  simp only [mul_pow] at t
  calc
    _ = (4^j*n^j*(j^j*j^j)) * n.choose b := by rw [mul_pow,mul_pow]; ring
    _ ≤ (a^j*c^j*(n-b-j)^j) * n.choose b := Nat.mul_le_mul_right _ t
    _ = (a^j*c^j) * ((n-b-j)^j * n.choose b) := by ring
    _ ≤ (j^j * a.choose j * (j^j * c.choose j)) * (n^j * (n-j).choose b) :=
      Nat.mul_le_mul (Nat.mul_le_mul (choose_lower ha) (choose_lower hc)) (remove_slots hb)
    _ = _ := by rw [mul_pow n (j*j),mul_pow j j]; ring

end PaperI
