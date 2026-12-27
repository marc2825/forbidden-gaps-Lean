import ForbiddenGaps.ScanMark

/-!
# The two ways a marked particle crosses one vacancy, Paper II C.1
-/
namespace Scan
open Words Words.Letter Compartments Symmetry Packing Sweep
variable {K J : Set ℕ} {a b u v w : Word} {i j n : ℕ}

/-- Shift a contact LR across one vacancy, moving R first. Its own gap
temporarily becomes one. No other restricted gap changes. -/
theorem shift_contact (h0 : 0 ∉ K) (h1 : 1 ∉ K)
    (g : Admissible K ((a ++ [L]) ++ R :: o :: b)) :
    Route K ((a ++ [L]) ++ R :: o :: b) ((a ++ [o] ++ [L]) ++ R :: b) 2 0 := by
  have h : Admissible K (a ++ L :: R :: o :: b) := by simpa using g
  obtain ⟨ha,_,hb⟩ := (Flip.admissible_LR _ _).mp h
  have t : Admissible K b := ((admissible_cons o _).mp hb).2
  have g₁ : Admissible K (a ++ L :: o :: R :: b) := by
    simp [admissible_append,admissible_cons,ha,t,lead,h1]
  have g₂ : Admissible K ((a ++ [o]) ++ L :: R :: b) :=
    (Flip.admissible_LR _ _).mpr ⟨append_o ha,h0,t⟩
  have x : Route K (a ++ L :: R :: o :: b) (a ++ L :: o :: R :: b) 1 0 :=
    .slide ⟨h,g₁,a++[L],b,R,by decide,.inr ⟨by simp,by simp⟩⟩
  have y : Route K (a ++ L :: o :: R :: b) (a ++ o :: L :: R :: b) 1 0 :=
    .slide ⟨g₁,by simpa using g₂,a,R::b,L,by decide,.inr ⟨rfl,rfl⟩⟩
  simpa using x.join y

/-- With a free left cut, just the marked R crosses the vacancy. -/
theorem shift_R (cut : last a ≠ some L) (g : Admissible K (a ++ R :: o :: b)) :
    Route K (a ++ R :: o :: b) ((a ++ [o]) ++ R :: b) 1 0 := by
  obtain ⟨x,y,_⟩ := (admissible_append _ _).mp g
  have t := ((admissible_cons o _).mp ((admissible_cons R _).mp y).2).2
  have k := free_right x t cut [o,R] (by simp)
  exact .slide ⟨g,by simpa using k,a,b,R,by decide,.inr ⟨rfl,by simp⟩⟩

/-- Process one vacancy and retain the mark and the stronger prefix condition. -/
theorem advance (h0 : 0 ∉ K) (h1 : 1 ∉ K) (m : Mark J a)
    (g : Admissible K (a ++ R :: o :: b)) :
    ∃ x, Mark J x ∧ Route K (a ++ R :: o :: b) (x ++ R :: b) 2 0 := by
  cases m with
  | here h => exact ⟨_,.here (append_o h),shift_contact h0 h1 g⟩
  | @past x y h no =>
    have u : Mark J ((x ++ L :: R :: y) ++ [o]) := by
      simpa using Mark.past (y := y++[o]) h (by simp [no])
    exact ⟨_,u,(shift_R (free_cut no) g).weaken (by decide) le_rfl⟩

end Scan
