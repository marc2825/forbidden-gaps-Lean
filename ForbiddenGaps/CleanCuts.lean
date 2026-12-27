import ForbiddenGaps.CanonicalClean

/-!
# Cutting the right cleaning at a free boundary, Paper II C.2
-/
namespace Batch
open Words Words.Letter Gaps Packing Sweep Compartments Metrics Passage Cleaning
open TwoRight (pad pad_succ pad_last)
variable {u v w p q t : Word} {i j k n : ℕ} {x y : Letter}

/-- The adjustment does not inspect the suffix once a particle is
present in the prefix or the suffix has no initial R. -/
theorem tuck_append (h : first p = none → first q ≠ some R) :
    tuck (p ++ q) = tuck p ++ q := by
  by_cases e : first p = some R
  · obtain ⟨i,t,f⟩ := first_split e
    change p = pad i (R :: t) at f
    subst p
    rw [show pad i (R :: t) ++ q = pad i (R :: (t ++ q)) by simp [pad],
        tuck_R,tuck_R]
    simp [pad]
  · have a : first (p ++ q) ≠ some R := by
      rw [first_append]
      cases k : first p with
      | none => exact h k
      | some x => simpa [k] using e
    rw [tuck,if_neg a,tuck,if_neg e]

/-- When there is no LR bond across a cut, C_R acts separately
on the two words. -/
theorem clean_joint (h : last p = some L → first q ≠ some R) :
    clean (p ++ q) = clean p ++ clean q := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    have e := ih (fun f => h (by rw [last_cons,f]; rfl))
    cases x with
    | L =>
      have g : first (clean p) = none → first (clean q) ≠ some R := by
        rw [first_clean,first_clean]
        intro a
        exact h (by rw [last_cons,last_eq_none_iff.mpr a]; rfl)
      rw [List.cons_append,clean,e,tuck_append g,clean,List.cons_append]
    | R => rw [List.cons_append,clean,e,clean,List.cons_append]
    | o => rw [List.cons_append,clean,e,clean,List.cons_append]

/-- An L at the cut separates the prefix from the right cleaning. -/
theorem clean_L_cut (p q : Word) :
    clean (p ++ L :: q) = clean p ++ L :: tuck (clean q) := by
  rw [clean_joint (by simp),clean]

/-- An exterior R run is fixed by cleaning. -/
theorem clean_run (n : ℕ) (w : Word) :
    clean (copies R n ++ w) = copies R n ++ clean w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show copies R (n+1) = R :: copies R n from List.replicate_succ]
    rw [List.cons_append,clean,ih,List.cons_append]

/-- A trailing vacancy run preceded immediately by L is unaffected
unless the next particle is R. -/
theorem clean_end (p : Word) (n : ℕ) :
    clean (p ++ [L] ++ copies o n) = clean p ++ [L] ++ copies o n := by
  have e : first (pad n []) = none := first_pad [] n
  have f : clean (pad n []) = pad n [] := clean_pad n []
  have t : tuck (pad n []) = pad n [] := by rw [tuck,e,if_neg (by decide)]
  have g := clean_L_cut p (pad n [])
  rw [f,t] at g
  simpa [pad,copies] using g

/-- The trailing vacancies exposed by the last L are the true exterior gap. -/
theorem trail_end (p : Word) (n : ℕ) : trail (p ++ [L] ++ copies o n) = n := by
  simp only [trail,List.reverse_append,List.reverse_singleton,copies,List.reverse_replicate,
    List.singleton_append]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.cons_append,lead_o,ih]

end Batch
