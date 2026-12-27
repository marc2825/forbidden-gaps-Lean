import ForbiddenGaps.BatchCharge

/-!
# Peeling the leftmost passive letter, Paper II C.2
-/
namespace Batch
open Words Words.Letter Gaps Packing Sweep Compartments Metrics Passage Cleaning
open TwoRight (pad pad_succ pad_last)
variable {u v w p q t : Word} {i j k n : ℕ} {x y : Letter}

/-- A route for u and v behind the same already processed prefix p.
The two coordinate sums charge slides and flips independently. -/
def Can (p u v : Word) : Prop :=
  Route star (clean (p ++ u)) (clean (p ++ v))
    (total L o R u v + fee p (erase R u)) (total o L R u v)

/-- Orient each batch independently, with equal prices in either direction. -/
theorem Can.back (h : Can p u v) (g : erase R u = erase R v) : Can p v u := by
  unfold Can at *
  rw [total_symm L o (passive_count g (by decide)),
    total_symm o L (passive_count g (by decide)),g] at h
  exact h.symm

/-- Process the head vacancy, matching the first j right particles and
sending k excess right particles beyond the vacancy. -/
theorem step_o (g : erase R u = erase R v)
    (h : Can (p ++ copies R j ++ [o]) (copies R k ++ u) v) :
    Can p (copies R (j+k) ++ o :: u) (copies R j ++ o :: v) := by
  have s := vacancy_run (p ++ copies R j) u k
  have c := peel row_roles (x := o) (by decide) (passive_count g (by decide)) j k
  have f := peel height_roles (x := o) (by decide) (passive_count g (by decide)) j k
  have e := pay_vacancy p (erase R u) j
  unfold Can at h ⊢
  rw [strip_run] at h
  rw [c,f,strip_head (show o ≠ R by decide)]
  simp only [if_true,show o ≠ L by decide,if_false]
  rw [show copies R (j+k) = copies R j ++ copies R k from List.replicate_add _ _ _]
  simp only [List.append_assoc,List.singleton_append] at s h e ⊢
  exact (s.join h).weaken (by omega) (by omega)

/-- Process the head left particle. The skeleton cost is exactly k and
the newly used slide allowance is covered by the drop in the fee. -/
theorem step_L (g : erase R u = erase R v)
    (h : Can (p ++ copies R j ++ [L]) (copies R k ++ u) v) :
    Can p (copies R (j+k) ++ L :: u) (copies R j ++ L :: v) := by
  have s := particle_run (p ++ copies R j) u k
  have c := peel row_roles (x := L) (by decide) (passive_count g (by decide)) j k
  have f := peel height_roles (x := L) (by decide) (passive_count g (by decide)) j k
  have e := pay_particle p u j
  unfold Can at h ⊢
  rw [strip_run] at h
  rw [c,f,strip_head (show L ≠ R by decide)]
  simp only [if_true,show L ≠ o by decide,if_false]
  rw [show copies R (j+k) = copies R j ++ copies R k from List.replicate_add _ _ _]
  simp only [List.append_assoc,List.singleton_append] at s h e ⊢
  exact (s.join h).weaken (by omega) (by omega)

/-- A single divider of either passive species may be removed. -/
theorem step (e : x ≠ R) (g : erase R u = erase R v)
    (h : Can (p ++ copies R j ++ [x]) (copies R k ++ u) v) :
    Can p (copies R (j+k) ++ x :: u) (copies R j ++ x :: v) := by
  cases x with
  | L => exact step_L g h
  | o => exact step_o g h
  | R => contradiction

end Batch
