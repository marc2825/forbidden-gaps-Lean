import ForbiddenGaps.PointMass

/-!
# Integer form of the two probability bounds in Paper I, Corollary 4.1
-/
namespace Counting
open Finset
variable {b m r : ℕ} {S : Finset ℕ}

/-- At each factor in the rising products the ratio is at least r/(b+1). -/
theorem rising_lower (le : r ≤ b+1) (m : ℕ) :
    r^m * (b+m).choose m ≤ (b+1)^m * (r+m-1).choose m := by
  by_cases zero : r = 0
  · subst r; cases m <;> simp
  induction m with
  | zero => simp
  | succ m ih =>
    have e : r+m-1+1 = r+m := by omega
    have f := Nat.succ_mul_choose_eq (r+m-1) m
    have g := Nat.succ_mul_choose_eq (b+m) m
    simp only [Nat.succ_eq_add_one,e] at f
    have point : r*(b+m+1) ≤ (b+1)*(r+m) := by
      calc
        _ = (b+1)*r + r*m := by ring
        _ ≤ (b+1)*r + (b+1)*m := Nat.add_le_add_left (Nat.mul_le_mul_right m le) _
        _ = _ := by ring
    rw [Nat.pow_succ,Nat.pow_succ,show r+m.succ-1 = r+m by omega]
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos m)
    calc
      _ = (r^m * (b+m).choose m) * (r*(b+m+1)) := by
        rw [Nat.mul_assoc (r^m*r),Nat.add_succ,← g,Nat.succ_eq_add_one]
        ring
      _ ≤ ((b+1)^m * (r+m-1).choose m) * ((b+1)*(r+m)) :=
        Nat.mul_le_mul ih point
      _ = _ := by
        rw [Nat.mul_assoc ((b+1)^m*(b+1)),← f]
        ring

/-- The slot distribution has at least (r/(b+1))^m of the total in every
r-element set, including r=0. -/
theorem slot_lower (hm : 1 ≤ m) (sub : ∀ t ∈ S, t ≤ b) :
    S.card^m * (b+m).choose m ≤ (b+1)^m * amount m b S := by
  have card : S.card ≤ b+1 := by
    rw [← card_range (b+1)]
    exact card_le_card fun t h => mem_range.mpr (Nat.lt_succ_of_le (sub t h))
  refine (rising_lower card m).trans (Nat.mul_le_mul_left _ ?_)
  cases m with
  | zero => omega
  | succ k =>
    rw [show S.card+k.succ-1 = S.card+k by omega]
    exact amount_lower sub k

/-- The probability at a single coordinate is at most r*m/(b+1). -/
theorem slot_upper (hm : 1 ≤ m) (b : ℕ) (S : Finset ℕ) :
    (b+1)*amount m b S ≤ S.card*m*(b+m).choose m := by
  cases m with
  | zero => omega
  | succ k =>
    have h := Nat.succ_mul_choose_eq (b+k) k
    calc
      _ ≤ (b+k+1)*(S.card*(b+k).choose k) :=
        Nat.mul_le_mul (by omega) (amount_upper S k b)
      _ = S.card*((b+k+1)*(b+k).choose k) := by ring
      _ = _ := by rw [h]; simp only [Nat.succ_eq_add_one,Nat.add_assoc]; ring

end Counting
