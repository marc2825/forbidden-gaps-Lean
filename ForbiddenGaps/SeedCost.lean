import ForbiddenGaps.EndSweep

/-!
# Linear budgets for access to the left end, Paper II, Lemma A.3
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

namespace Seed
variable {x y z : Word}

/-- One unit pays for a window of the whole current word. -/
def Pay (K : Set ℕ) (p : ℕ) (u v : Word) (i : ℕ) :=
  Budget K u v (i * (price p*u.length))

/-- Normalize a single local operation. -/
theorem pay (h : Budget K u v (price p*u.length)) : Pay K p u v 1 := by
  simpa [Pay] using h

/-- The endpoints have the same content. -/
theorem Pay.perm (d : Pay K p u v i) : u.Perm v := Budget.perm d

/-- A legal starting word stays legal along a paid path. -/
theorem Pay.good (d : Pay K p u v i) (g : Admissible K u) :
    Admissible K v := Budget.good d g

/-- Add budgets using length preservation at the intermediate word. -/
theorem Pay.join (d : Pay K p u v i) (f : Pay K p v w j) : Pay K p u w (i+j) := by
  have e := d.perm.length_eq
  unfold Pay at *
  rw [Nat.add_mul]
  rw [← e] at f
  exact d.join f

/-- Keep an admissible free left exterior. -/
theorem Pay.left (d : Pay K p u v i) (f : Pile.Left K a) :
    Pay K p (a ++ u) (a ++ v) i :=
  ((show Budget K u v _ from d).left f).weaken
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by simp)))

/-- Keep an admissible free right exterior. -/
theorem Pay.right (d : Pay K p u v i) (f : Pile.Right K b) :
    Pay K p (u ++ b) (v ++ b) i :=
  ((show Budget K u v _ from d).right f).weaken
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by simp)))

/-- Any one or two swaps in a nonempty word fit in one unit. -/
theorem short (p : ℕ) (d : Budget K u v i) (le : i ≤ 2) (pos : 0 < u.length) :
    Pay K p u v 1 := by
  apply pay
  apply d.weaken
  exact le.trans (by simpa using Nat.mul_le_mul (show 2 ≤ price p by unfold price; omega) pos)

/-- Access to the block Q within a specified number of units. -/
def Goal (K : Set ℕ) (p : ℕ) (u : Word) (i : ℕ) :=
  ∃ v, Pay K p u (Q ++ v) i

/-- Allow additional units in the target budget. -/
theorem Goal.weaken (h : Goal K p u i) (d : i ≤ j) : Goal K p u j := by
  obtain ⟨v,e⟩ := h
  exact ⟨v,Budget.weaken e (Nat.mul_le_mul_right _ d)⟩

/-- Prepend a path to a proof of left-end access. -/
theorem Pay.thenGoal (d : Pay K p u v i) (f : Goal K p v j) : Goal K p u (i+j) := by
  obtain ⟨w,h⟩ := f
  exact ⟨w,d.join h⟩

/-- Pay for the already proved final sweep inside a larger word. -/
theorem exposed (r : Rules K p) (g : Admissible K ((a ++ Q) ++ b))
    (cut : first b ≠ some R) : Goal K p ((a ++ Q) ++ b) 7 := by
  obtain ⟨v,h⟩ := carry r (prefix_good g)
  have d := h.right (b := b) ⟨suffix_good g,cut⟩
  refine ⟨v ++ b,?_⟩
  rw [← List.append_assoc Q]
  unfold Pay
  rw [← Nat.mul_assoc]
  exact d.weaken (Nat.mul_le_mul_left _ (by simp))

/-- Flip RL to LR at any position, including either endpoint. -/
theorem up (r : Rules K p) (g : Admissible K (a ++ R :: L :: b)) :
    Budget K (a ++ R :: L :: b) (a ++ L :: R :: b) 1 :=
  edge ⟨g,Flip.flip_RL_LR r.zero g,.mk a b R L (by decide)⟩

end Seed

end Park
