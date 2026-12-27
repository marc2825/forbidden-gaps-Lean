import ForbiddenGaps.ExactCounts

/-!
# Reflecting a transport leg, Paper II, Appendix C
-/
namespace Passage
open Words Words.Letter Compartments Gaps Metrics Symmetry
variable {u v : Word} {n : ℕ}

/-- Reflect an arbitrary walk, keeping its length. -/
theorem swap_reflect (h : Steps Swap u v n) : Steps Swap (sigma u) (sigma v) n := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (swap_sigma e) ih

/-- Reflection preserves the same-content condition for a pair. -/
theorem reflect_perm (p : u.Perm v) : (sigma u).Perm (sigma v) := by
  unfold sigma
  exact (List.reverse_perm _).trans ((p.map _).trans (List.reverse_perm _).symm)

/-- Reflection is an isometry for the ambient metric. -/
theorem reflect_distance (p : u.Perm v) :
    distance Swap (sigma u) (sigma v) = distance Swap u v := by
  have x := shortest p
  have y := shortest (reflect_perm p)
  refine le_antisymm (y.2 _ (swap_reflect x.1)) (x.2 _ ?_)
  simpa only [sigma_sigma] using swap_reflect y.1

/-- The prescribed flip count is invariant under reflection. -/
theorem reflect_flips (p : u.Perm v) :
    binary o (sigma u) (sigma v) = binary o u v := by
  have g : (erase o u).Perm (erase o v) := p.filter _
  simp only [binary,erase_o,skeleton_sigma] at g ⊢
  exact reflect_distance g

/-- Erasing R after reflection amounts to erasing L before it. -/
theorem mirror_L (u : Word) : erase R (sigma u) = sigma (erase L u) := by
  simpa only [sigma_sigma] using congrArg sigma (Cleaning.erase_mirror (sigma u)).symm

/-- The total unrestricted length covers the skeleton cost. -/
theorem skeleton_le (p : u.Perm v) : binary o u v ≤ distance Swap u v := by
  rw [split_distance p]
  omega

end Passage
