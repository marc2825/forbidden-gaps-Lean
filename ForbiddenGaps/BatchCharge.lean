import ForbiddenGaps.BatchPrice
import ForbiddenGaps.BatchFlip

/-!
# Charging each vacancy at most four slides, Paper II C.2
-/
namespace Batch
open Words Words.Letter Gaps Packing Sweep Compartments Metrics Passage Cleaning
open TwoRight (pad pad_succ pad_last)
variable {u v w p q t : Word} {i j k n : ℕ} {x y : Letter}

/-- Erasing all right particles from a word leaves a passive list.
Its initial R run can be removed for free. -/
theorem strip_run (i : ℕ) (u : Word) :
    erase R (copies R i ++ u) = erase R u := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show copies R (i+1) = R :: copies R i from List.replicate_succ,List.cons_append]
    simp [erase] at ih ⊢

/-- Read the head of the passive list behind any initial run of Rs. -/
theorem strip_head (e : x ≠ R) (i : ℕ) (u : Word) :
    erase R (copies R i ++ x :: u) = x :: erase R u := by
  rw [strip_run]
  simp [erase,e]

/-- The number of occurrences of a passive letter survives deletion. -/
theorem keep_count (e : x ≠ R) (u : Word) : (erase R u).count x = u.count x := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    by_cases f : a = R
    · subst a
      simp [erase] at ih ⊢; simpa [e.symm] using ih
    · unfold erase at *
      simp [List.count_cons,ih,f]

/-- Two equal passive lists contain each passive species equally often. -/
theorem passive_count (g : erase R u = erase R v) (e : x ≠ R) : u.count x = v.count x := by
  rw [← keep_count e u,← keep_count e v,g]

/-- Erasing Rs can only extend the initial vacancy run. -/
theorem lead_strip (u : Word) : lead u ≤ lead (erase R u) := by
  induction u with
  | nil => exact le_rfl
  | cons a u ih =>
    cases a with
    | o => simpa [erase] using ih
    | L => exact Nat.zero_le _
    | R => exact Nat.zero_le _

/-- Remaining slide allowance at the cut after p with passive suffix s.
Three slides per trailing vacancy of p are available at the next L.
In s, a leading vacancy cannot be charged to an earlier L again. -/
def fee (p s : Word) : ℕ := 3*trail p + 4*s.count o - lead s

/-- Extending the prefix by Rs may empty its last vacancy gap. -/
theorem trail_run (p : Word) (j : ℕ) : trail (p ++ copies R j) ≤ trail p := by
  cases j with
  | zero => simp [copies]
  | succ j =>
    rw [show copies R (j+1) = copies R j ++ [R] from List.replicate_succ',
      ← List.append_assoc]
    simp [trail]

/-- A passive vacancy enters the processed prefix without increasing
the total remaining slide budget. -/
theorem pay_vacancy (p s : Word) (j : ℕ) :
    fee (p ++ copies R j ++ [o]) s ≤ fee p (o :: s) := by
  have h := trail_run p j
  have a : trail (p ++ copies R j ++ [o]) = trail (p ++ copies R j) + 1 := by
    simp [trail]
  unfold fee
  rw [a]
  simp only [lead_o,List.count_cons,beq_self_eq_true,ite_true]
  omega

/-- At L, pay three slides per exposed vacancy on the left and one on
the right. The new prefix ends in L and has no trailing vacancies. -/
theorem pay_particle (p u : Word) (j : ℕ) :
    3*trail (p ++ copies R j) + lead u + fee (p ++ copies R j ++ [L]) (erase R u) ≤
      fee p (L :: erase R u) := by
  have h := trail_run p j
  have a : trail (p ++ copies R j ++ [L]) = 0 := by simp [trail]
  have k := lead_strip u
  have g : lead (erase R u) ≤ (erase R u).count o := lead_le_count
  unfold fee
  rw [a]
  simp only [lead_L,List.count_cons]
  omega

end Batch
