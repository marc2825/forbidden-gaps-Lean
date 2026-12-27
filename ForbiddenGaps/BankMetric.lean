import ForbiddenGaps.CellVacancy

/-!
# Changing the active letter in the ambient metric of Lemma 4.6, Paper II
-/
namespace Bank
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
open Partitioning
variable {d e g C : ℕ}

/-- Interchange the names of R and the vacancy in the unrestricted
graph. We never apply this substitution to a constrained path. -/
def rename : Letter → Letter
  | L => L
  | o => R
  | R => o

/-- Apply the transposition of names to a word. -/
def turn (w : Word) : Word := w.map rename

/-- Applying the name change twice fixes the word. -/
theorem involution (w : Word) : turn (turn w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [turn,rename] at ih ⊢ <;> exact ih

/-- The name change reflects an exact sequence of unrestricted swaps. -/
theorem map_steps (s : Steps Swap u v n) : Steps Swap (turn u) (turn v) n := by
  induction s with
  | nil => exact .nil _
  | cons h _ ih =>
    refine .cons ?_ ih
    cases h with
    | mk a b x y ne =>
      have k : rename x ≠ rename y := by cases x <;> cases y <;> simp_all [rename]
      simpa only [turn,List.map_append,List.map_cons] using
        Swap.mk (turn a) (turn b) (rename x) (rename y) k

/-- Unrestricted distance is invariant under the name change. -/
theorem isometry (p : u.Perm v) :
    distance Swap (turn u) (turn v) = distance Swap u v := by
  have e : (turn u).Perm (turn v) := p.map rename
  have f := map_steps (shortest e).1
  rw [involution,involution] at f
  exact le_antisymm ((shortest e).2 _ (map_steps (shortest p).1)) ((shortest p).2 _ f)

/-- Skeleton in the renamed word is passive projection before renaming. -/
theorem projection (u : Word) : skeleton (turn u) = turn (erase R u) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    unfold turn erase at *
    cases a <;> simp [rename,ih]

/-- The moving population becomes the vacancy population. -/
theorem population (w : Word) : (turn w).count o = w.count R := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [turn,rename] at ih ⊢ <;> exact ih

/-- Aligned cells with the same number of moving particles have
equal content. -/
theorem perm (h : erase R u = erase R v) (f : u.count R = v.count R) : u.Perm v := by
  have q : (turn u).Perm (turn v) :=
    Vacancy.perm (by rw [projection,projection,h]) (by rw [population,population,f])
  have e : (turn (turn u)).Perm (turn (turn v)) := q.map rename
  rwa [involution,involution] at e

/-- A right-particle pile becomes a pure vacancy pile. -/
theorem run (i : ℕ) : turn (copies R i) = copies o i := by simp [turn,copies,rename]

/-- A pile of the moving letter is invisible in the passive projection. -/
theorem blank (i : ℕ) : erase R (copies R i) = [] := by simp [erase,copies]

/-- The name change acts independently on each factor. -/
theorem factors (u v : Word) : turn (u ++ v) = turn u ++ turn v := List.map_append

end Bank
