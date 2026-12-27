import ForbiddenGaps.PhaseGuard

/-!
# Read the word from the other end
-/
namespace Passage
open Words Words.Letter Compartments
variable {c : ℕ → Letter} {xs ys zs : List ℕ} {u v w : Word} {x y : ℕ}
  {A B C : Letter} {n : ℕ}

/-- A reversed list has the opposite within-letter order. -/
theorem rev_within (s : Stable c xs) : Within c (· ≥ ·) xs.reverse := by
  unfold Within
  rw [List.pairwise_reverse]
  apply List.Pairwise.imp _ s
  exact fun h e => h e.symm

/-- Equivalent form of an adjacent pair after reversal. -/
theorem reverse_pair (p t : List ℕ) (x y : ℕ) :
    (p ++ x :: y :: t).reverse = t.reverse ++ y :: x :: p.reverse := by simp

/-- A local ordering condition on A is also valid from the other end. -/
theorem rev_quiet (q : Quiet c (· ≤ ·) A xs) : Quiet c (· ≥ ·) A xs.reverse := by
  intro p x y t eq h
  have e := congrArg List.reverse eq
  rw [List.reverse_reverse,reverse_pair] at e
  exact q _ _ _ _ e h.symm

/-- A directed phase preserves the alternative for preceding positions too. -/
theorem Phase.back (p : Phase c A xs ys n) (g : Guard c (· ≥ ·) xs.reverse) :
    Guard c (· ≥ ·) ys.reverse := by
  induction p with
  | stop => exact g
  | @step p t z x y k h _ _ _ ih =>
    apply ih
    rw [reverse_pair] at g ⊢
    exact guard_swap _ _ (show x ≥ y from h.le) g

end Passage
