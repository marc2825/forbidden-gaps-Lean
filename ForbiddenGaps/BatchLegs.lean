import ForbiddenGaps.BatchTheorem

/-!
# Sharpening the two outer legs of Paper II, Theorem C.3
-/
namespace Batch
open Words Words.Letter Gaps Sweep Compartments Metrics Passage Cleaning
open TwoRight (pad pad_succ pad_last)
variable {u v w p q t : Word} {i j k n : ℕ} {x y : Letter}

variable {J : Set ℕ}

open Symmetry

/-- In an initial band, one extra slide per vacancy pays for the
initial right cleaning. Only the starting word needs to be admissible. -/
theorem begin_R (g : InitialInterval J) (a : Admissible J u)
    (p : u.Perm v) (e : erase R u = erase R v) :
    Route J u (clean v) (distance Swap u v - binary o u v + 5*u.count o) (binary o u v) := by
  have d : Route J u (clean u) (u.count o) 0 := (right u).path g [] a
  have b := (route_R p e).relax (K := J) (star_good g.1 g.2.1)
  exact (d.join b).weaken (by omega) (by omega)

/-- The canonical left cleaning has the left checkpoint properties. -/
theorem left (w : Word) : Checkpoint L w (leftClean w) :=
  mirror_checkpoint (right (sigma w)).checkpoint

/-- The final left cleaning is reversed behind the reflected batch. -/
theorem end_L (g : InitialInterval J) (b : Admissible J v)
    (p : u.Perm v) (e : erase L u = erase L v) :
    Route J (leftClean u) v (distance Swap u v - binary o u v + 5*u.count o) (binary o u v) := by
  have d : Route J (sigma v) (clean (sigma v)) ((sigma v).count o) 0 :=
    (right (sigma v)).path g [] (admissible_sigma.mpr b)
  have r := d.mirror.symm
  rw [sigma_sigma,count_sigma_o,← p.count_eq] at r
  have a := (route_L p e).relax (K := J) (star_good g.1 g.2.1)
  exact (a.join r).weaken (by omega) (by omega)

end Batch
