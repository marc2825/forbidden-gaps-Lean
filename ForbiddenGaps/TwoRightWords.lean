import ForbiddenGaps.TwoRightBarrier

/-!
# Actual endpoints and lower bounds, Paper II 5.1(b)

The auxiliary parameter t counts trailing vacancies. It is zero for both
endpoints of the proposition and increases by one in the path induction.
-/
namespace TwoRight
open Words Words.Letter Compartments
variable {K : Set ℕ} {w : Word} {n s t i : ℕ}

/-- Prefix a word with j vacancies. -/
def pad (j : ℕ) (w : Word) := List.replicate j o ++ w

/-- The initial word R o^n L o^s R, with optional trailing vacancies. -/
def source (n s t : ℕ) := R :: pad n (L :: pad s (R :: pad t []))

/-- The target L R o^(n+s) R, with optional trailing vacancies. -/
def target (n s t : ℕ) := L :: R :: pad (n+s) (R :: pad t [])

/-- Empty padding has no effect. -/
@[simp] theorem pad_zero (w : Word) : pad 0 w = w := rfl

/-- Add a vacancy at the left end of a run. -/
theorem pad_succ (i : ℕ) (w : Word) : pad (i+1) w = o :: pad i w := by
  simp [pad,List.replicate_succ]

/-- Add a vacancy at the right end of a run. -/
theorem pad_last (i : ℕ) (w : Word) : pad (i+1) w = pad i (o :: w) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pad_succ,pad_succ i (o :: w),ih]

/-- Padding leaves both particle counts unchanged. -/
@[simp] theorem pad_L (i : ℕ) (w : Word) : (pad i w).count L = w.count L := by
  simp [pad,List.count_replicate]

/-- Padding preserves the R count for the inside statistic. -/
@[simp] theorem pad_R (i : ℕ) (w : Word) : (pad i w).count R = w.count R := by
  simp [pad,List.count_replicate]

/-- The position sum increases by i for each L. -/
@[simp] theorem pad_position (i : ℕ) (w : Word) : position (pad i w) = i*w.count L + position w := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pad_succ,position,pad_L,ih,Nat.succ_mul]
    omega

/-- Vacancies do not affect particle order. -/
@[simp] theorem pad_rank (i : ℕ) (w : Word) : rank (pad i w) = rank w := by
  induction i with
  | zero => rfl
  | succ i ih => simp [pad_succ,rank,ih]

/-- A padded run is counted precisely when there is one R to its right. -/
@[simp] theorem pad_inside (i : ℕ) (w : Word) :
    inside (pad i w) = (if w.count R = 1 then i else 0) + inside w := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pad_succ,inside,pad_R,ih]
    simp only [true_and]
    split_ifs <;> omega

/-- The initial potential exceeds the target potential by exactly 3n+1. -/
theorem endpoint_values (n s : ℕ) :
    potential s n (source n s 0) = 3*n+1 ∧ potential s n (target n s 0) = 0 ∧
      position (source n s 0) = n+1 ∧ position (target n s 0) = 0 := by
  simp [potential,source,target,position,rank,inside]
  omega

/-- A leading run does not affect admissibility. -/
@[simp] theorem pad_legal (i : ℕ) (w : Word) : Admissible K (pad i w) ↔ Admissible K w := by
  induction i with
  | zero => rfl
  | succ i ih => simp [pad_succ,admissible_cons,ih]

/-- Leading vacancies preserve the identity of the first particle. -/
@[simp] theorem pad_first (i : ℕ) (w : Word) : first (pad i w) = first w := by
  induction i with
  | zero => rfl
  | succ i ih => simp [pad_succ,ih]

/-- The first particle is preceded by the additional i vacancies. -/
@[simp] theorem pad_lead (i : ℕ) (w : Word) : lead (pad i w) = i + lead w := by
  induction i with
  | zero => simp
  | succ i ih => rw [pad_succ,lead,ih]; omega

/-- Every intermediate RLR word used in the construction is admissible. -/
theorem source_good (bound : Initial K s) (hi : i ≤ s) (n t : ℕ) :
    Admissible K (source n i t) := by
  simp [source,admissible_cons,first,lead,(bound i).mpr hi,show Admissible K [] from admissible_of_L_not_mem (by simp)]

/-- The target's only bond has gap zero. -/
theorem target_good (bound : Initial K s) (n t : ℕ) : Admissible K (target n s t) := by
  simp [target,admissible_cons,first,lead,(bound 0).mpr (Nat.zero_le _),show Admissible K [] from admissible_of_L_not_mem (by simp)]

/-- The lower bound applies to every legal path, even with repeated flips. -/
theorem legal_lower (bound : Initial K s)
    (p : Steps (Edge (Admissible K)) (source n s 0) (target n s 0) i) : 3*n+1 ≤ i := by
  have h := path_bound bound (by simp [source]) (by simp [source]) p n
  rw [(endpoint_values n s).1,(endpoint_values n s).2.1,zero_add] at h
  exact h

/-- The unrestricted lower bound is the displacement of the unique L. -/
theorem ambient_lower (p : Steps Swap (source n s 0) (target n s 0) i) : n+1 ≤ i := by
  have h := position_bound p
  rw [(endpoint_values n s).2.2.1,(endpoint_values n s).2.2.2,zero_add] at h
  exact h

end TwoRight
