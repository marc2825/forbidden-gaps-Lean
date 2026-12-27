import ForbiddenGaps.CopyShortest

/-!
# Stopping-time estimate, Paper II, Lemma A.1

Record the traversed path as a sequence of shortest slide segments
separated by individual flips. The final segment may stop early.
-/
namespace Copies
open Words Words.Letter Compartments Gaps Metrics Passage Symmetry
variable {K : Set ℕ} {u v w a b t : Word} {n i j k p f ρ : ℕ}

variable {x y z : Mark} {l r : ℕ}

/-- A stopped path, indexed by its four counters. Empty slide segments
permit consecutive flips or a stop immediately after a flip. Endpoint
bounds suffice, so no hypothesis is needed about the unvisited suffix. -/
inductive Stopped (K : Set ℕ) (p : ℕ) : Mark → Mark → ℕ → ℕ → ℕ → ℕ → Prop
  | finish {x y : Mark} {n l : ℕ}
      (t : Trail K x y n l 0 0) (s : ShortPrefix K x.word y.word n)
      (a : x.height ≤ p) (b : y.height ≤ p) :
      Stopped K p x y n l 0 0
  | next {x y z w : Mark} {n l m u v f i : ℕ}
      (t : Trail K x y n l 0 0) (s : ShortPrefix K x.word y.word n)
      (a : x.height ≤ p) (b : y.height ≤ p)
      (e : Move y z i) (h : Words.Flip y.word z.word)
      (tail : Stopped K p z w m u v f) :
      Stopped K p x w (n+(m+1)) (l+u) (v+i) (f+1)

/-- Stopping certificates describe genuine paths with the same counters. -/
theorem Stopped.trail (h : Stopped K p x y n l r f) : Trail K x y n l r f := by
  induction h with
  | finish t _ _ _ => exact t
  | next t _ _ _ e h _ ih =>
    have g := Words.Reach.prop t.steps.reach t.start
    simpa using t.join (Trail.flip g e h ih)

/-- Each completed or truncated slide segment charges at most p. Each
intervening flip charges at most one. -/
theorem Stopped.bound (h : Stopped K p x y n l r f) : l ≤ (f+1)*p ∧ r ≤ f := by
  induction h with
  | finish t s a b => simpa using p_slides t s a b
  | next t s a b e _ _ ih =>
    have step := p_slides t s a b
    have tag := e.le
    rw [Nat.succ_mul]
    constructor <;> omega

/-- Lemma A.1, second assertion. The lifted prefix has its exact length
and respects the stated allowance for any upper bound F on the flip count. -/
theorem lemma_A_1_stop (h : Stopped K p x y n l r f) {F : ℕ} (hf : f ≤ F) (ρ : ℕ) :
    Steps (Edge (Admissible K)) (x.expand ρ) (y.expand ρ) (n + ρ*(l+r)) ∧
      ρ*(l+r) ≤ ρ*((F+1)*p + F) := by
  exact ⟨lemma_A_1_lift h.trail ρ,Nat.mul_le_mul_left _
    (Nat.add_le_add (h.bound.1.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hf)))
      (h.bound.2.trans hf))⟩

end Copies
