import ForbiddenGaps.CleanCuts

/-!
# Parking the two exterior gaps of a batch, Paper II C.2
-/
namespace Batch
open Words Words.Letter Gaps Packing Sweep Compartments Metrics Passage Cleaning
open TwoRight (pad pad_succ pad_last)
variable {u v w p q t : Word} {i j k n : ℕ} {x y : Letter}

/-- Translate a fixed contact to the right, leaving the entire adjacent
vacancy gap before its L. The only temporary bond gap is one. -/
theorem park_left (g : Admissible star (p ++ L :: R :: pad i q)) :
    Route star (p ++ L :: R :: pad i q) (p ++ pad i (L :: R :: q)) (2*i) 0 := by
  induction i generalizing p with
  | zero => exact .nil _
  | succ i ih =>
    rw [pad_succ] at g
    have h := Scan.shift_contact (a := p) (b := pad i q)
      star_interval.1 star_interval.2.1 (by simpa using g)
    have r : Route star (p ++ L :: R :: o :: pad i q)
        ((p ++ [o]) ++ L :: R :: pad i q) 2 0 := by simpa using h
    have d := ih (r.good g)
    rw [pad_succ,pad_succ,show p ++ o :: pad i (L :: R :: q) =
        (p ++ [o]) ++ pad i (L :: R :: q) by simp]
    exact (r.join d).weaken (by omega) le_rfl

/-- Unpark the right-hand gap after the batch. The fixed last R of
the moved run makes all of these slides legal. -/
theorem unpark_right (h : last p ≠ some L)
    (g : Admissible star (p ++ tuck (clean q))) :
    Route star (p ++ tuck (clean q)) (p ++ clean q) (lead q) 0 := by
  by_cases e : first q = some R
  · obtain ⟨i,t,d⟩ := first_split e
    change q = pad i (R :: t) at d
    subst q
    rw [clean_pad,clean,tuck_R] at g ⊢
    have gp := ((admissible_append _ _).mp g).1
    have z : lead (pad i (R :: t)) = i := by
      clear g e
      induction i with
      | zero => rfl
      | succ i ih => rw [pad_succ,lead_o]; exact congrArg Nat.succ ih
    rw [z]
    have r := one (p := R) (by decide) (by decide) (by decide)
      (free_right gp (good t) h) i
    simpa [pad,copies] using r.symm
  · rw [tuck,first_clean,if_neg e]
    exact (Route.nil _).weaken (Nat.zero_le _) le_rfl

/-- A nonempty R run leaves an unrestricted cut on its right. -/
theorem run_last (a : Word) (n : ℕ) : last (a ++ copies R (n+1)) ≠ some L := by
  rw [show copies R (n+1) = copies R n ++ [R] from List.replicate_succ',
    ← List.append_assoc]
  simp [last]

end Batch
