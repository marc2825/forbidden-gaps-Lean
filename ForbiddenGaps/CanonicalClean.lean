import ForbiddenGaps.BatchBound

/-!
# The concrete right cleaning in Paper II, Lemma C.2
-/
namespace Batch
open Words Words.Letter Gaps Packing Sweep Compartments Metrics Passage Cleaning
open TwoRight (pad pad_succ pad_last)
variable {u v w p q t : Word} {i j k n : ℕ} {x y : Letter}

/-- If the first particle is R, put the leading vacancies behind that R. -/
def tuck (w : Word) : Word :=
  if first w = some R then R :: pad (lead w) (w.drop (lead w + 1)) else w

/-- An exposed R moves to the front even when the initial gap is empty. -/
theorem tuck_R (n : ℕ) (w : Word) : tuck (pad n (R :: w)) = R :: pad n w := by
  have e : lead (pad n (R :: w)) = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pad_succ,lead_o,ih]
  rw [tuck,e,if_pos (show first (pad n (R :: w)) = some R from first_pad _ _)]
  have d : (pad n (R :: w)).drop (n+1) = w := by
    clear e
    induction n with
    | zero => rfl
    | succ n ih => rw [pad_succ,List.drop_succ_cons,ih]
  rw [d]

/-- The canonical C_R of Appendix C. At each L the first R of the
following column crosses just the initial vacancies of that column. -/
def clean : Word → Word
  | [] => []
  | L :: u => L :: tuck (clean u)
  | R :: u => R :: clean u
  | o :: u => o :: clean u

/-- Cleaning keeps the first particle, including the empty skeleton. -/
theorem first_clean (w : Word) : first (clean w) = first w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [clean,ih]

/-- Exterior vacancies are unaffected by right cleaning. -/
theorem clean_pad (n : ℕ) (w : Word) : clean (pad n w) = pad n (clean w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pad_succ,pad_succ,clean,ih]

/-- A full bond gap moves just past the following R. -/
theorem clean_bond (n : ℕ) (w : Word) :
    clean (L :: pad n (R :: w)) = L :: R :: pad n (clean w) := by
  rw [clean,clean_pad,clean,tuck_R]

/-- An initial letter outside a bond needs no correction. -/
theorem clean_free (h : x = L → first w ≠ some R) :
    clean (x::w) = x :: clean w := by
  cases x with
  | L => rw [clean,tuck,first_clean,if_neg (h rfl)]
  | R => rfl
  | o => rfl

/-- C_R satisfies all the right-checkpoint conditions, including the
slide bound behind an arbitrary prefix in any initial band. -/
theorem right (w : Word) : Right w (clean w) := by
  induction n : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    cases w with
    | nil => exact ⟨admissible_nil,rfl,rfl,fun _ _ _ => .nil _⟩
    | cons x w =>
      by_cases k : x = L ∧ first w = some R
      · obtain ⟨rfl,f⟩ := k
        obtain ⟨i,t,e⟩ := first_split f
        change w = pad i (R :: t) at e
        subst w
        rw [clean_bond]
        exact keep_bond (ih t.length (by simp [pad] at n; omega) t rfl) i
      · have h : x = L → first w ≠ some R := fun a b => k ⟨a,b⟩
        rw [clean_free h]
        exact keep_head (ih w.length (by simp at n; omega) w rfl) h

/-- The cleaned word is legal for the auxiliary allowed set {0,1}. -/
theorem good (w : Word) : Admissible star (clean w) :=
  low_good (Scan.packed_low star_interval.1 (right w).packed)

end Batch
