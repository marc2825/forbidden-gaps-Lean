import ForbiddenGaps.SweepSlides

/-!
# One marked R in a rightward scan, Paper II, Proposition C.1

The current word is a ++ R :: b. The marked R either ends a contact
or is preceded in the skeleton by R. The prefix before the last contact
may obey the stricter rule J. This is needed in the reflected scan.
-/
namespace Scan
open Words Words.Letter Compartments Symmetry Packing Sweep
variable {K J : Set ℕ} {a b u v w : Word} {i j n : ℕ}

/-- A contact followed by the marked R, possibly with other Rs and
vacancies in between. The first case marks the R of the contact itself. -/
inductive Mark (J : Set ℕ) : Word → Prop where
  | here {x} : Admissible J x → Mark J (x ++ [L])
  | past {x y} : Admissible J x → L ∉ y → Mark J (x ++ L :: R :: y)

/-- Appending a vacancy leaves all existing bond gaps unchanged. -/
theorem append_o (g : Admissible J a) : Admissible J (a ++ [o]) :=
  (admissible_append _ _).mpr ⟨g,admissible_of_L_not_mem (by simp),by simp⟩

/-- With gap zero permitted, the processed prefix obeys rule J. -/
theorem Mark.good (m : Mark J a) (z : 0 ∉ J) : Admissible J a := by
  cases m with
  | here h =>
    exact (admissible_append _ _).mpr ⟨h,admissible_of_R_not_mem (by simp),by simp⟩
  | past h no => exact (Flip.admissible_LR _ _).mpr ⟨h,z,admissible_of_L_not_mem no⟩

/-- A second R lying after the last contact has a free left cut. -/
theorem free_cut (no : L ∉ b) : last (a ++ L :: R :: b) ≠ some L := by
  have lb : last b ≠ some L := fun h => no (List.mem_reverse.mp (first_mem h))
  rw [last_append,last_cons,last_cons]
  cases e : last b with
  | none => simp
  | some x => cases x <;> simp_all

/-- Transfer the mark to a consecutive R without moving either one. -/
theorem Mark.transfer (m : Mark J a) : Mark J (a ++ [R]) := by
  cases m with
  | @here x h => simpa using Mark.past (y := []) h (by simp)
  | @past x y h no => simpa using Mark.past (y := y++[R]) h (by simp [no])

/-- At the end of a scan a contact remains and no L lies to its right. -/
theorem Mark.finish (m : Mark J a) :
    ∃ x y, a ++ [R] = x ++ L :: R :: y ∧ Admissible J x ∧ L ∉ y := by
  cases m with
  | @here x h => exact ⟨x,[],by simp,h,by simp⟩
  | @past x y h no => exact ⟨x,y++[R],by simp,h,by simp [no]⟩

end Scan
