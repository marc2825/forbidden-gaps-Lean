import ForbiddenGaps.FlowLarge

/-!
# Composing consecutive vacancy transfers, Paper II, Lemma 4.6
-/
namespace Vacancy
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Park Counting Gaps Slides
variable {x y z : Word} {M i₁ i₂ : ℕ}

/-- An excess allowance above the unrestricted distance of the
specified endpoints, together with a legal path. -/
noncomputable def Near (K : Set ℕ) (u v : Word) (n : ℕ) :=
  Budget K u v (distance Swap u v+n)

/-- The excess budget is unchanged by path reversal. -/
theorem Near.reverse (h : Near K u v n) : Near K v u n := by
  unfold Near at h ⊢
  rw [symmetric h.perm.symm]
  exact h.symm

/-- Widen the excess allowance. -/
theorem Near.weaken (h : Near K u v n) (le : n ≤ m) : Near K u v m := by
  unfold Near at h ⊢
  exact h.weaken (Nat.add_le_add_left le _)

/-- Supply a pile of size d from the left pair of cells to the right.
The two local excess allowances simply add. -/
theorem join (sx : skeleton x = skeleton y) (su : skeleton u = skeleton v)
    (fx : Pile.Left K y) (fu : Pile.Right K u)
    (left : Near K x (y ++ copies o d) i)
    (right : Near K (copies o d ++ u) v j) :
    Near K (x ++ u) (y ++ v) (i+j) := by
  unfold Near at left right ⊢
  have l := left.perm.count_eq o
  have r := right.perm.count_eq o
  simp only [List.count_append,holes] at l r
  have a := left.right fu
  rw [List.append_assoc y] at a
  rw [split sx su d l r]
  exact (a.join (right.left fx)).weaken (by omega)

/-- A pair of factorizations with a common skeleton in each cell.
The factorization is a property of actual words, with no prescribed
surplus schedule or intermediate target. -/
inductive Aligned (K : Set ℕ) (M : ℕ) : Word → Word → Prop
  | nil : Aligned K M [] []
  | cons {x y u v : Word} (a : Cell K M x) (b : Cell K M y)
      (sk : skeleton x = skeleton y) (tail : Aligned K M u v) :
      Aligned K M (x ++ u) (y ++ v)

/-- Any concatenation of aligned cells is an admissible right
exterior. A contact can occur anywhere in the first cell. -/
theorem Cell.extend (c : Cell K M x) (f : Pile.Right K u) : Pile.Right K (x ++ u) := by
  refine ⟨(admissible_append _ _).mpr ⟨c.1.1,f.1,fun t => (c.1.2 t).elim⟩,?_⟩
  rw [first_append]
  cases h : first x with
  | none => simpa using f.2
  | some s =>
    have e : s ≠ R := by rintro rfl; exact c.2.1.2 h
    simpa using e

/-- Alignment gives the global skeleton and both free initial cuts. -/
theorem Aligned.info (h : Aligned K M u v) :
    skeleton u = skeleton v ∧ Pile.Right K u ∧ Pile.Right K v := by
  induction h with
  | nil => exact ⟨rfl,empty_right K,empty_right K⟩
  | cons a b s _ ih =>
    exact ⟨by rw [skeleton_append,skeleton_append,s,ih.1],a.extend ih.2.1,b.extend ih.2.2⟩

end Vacancy
