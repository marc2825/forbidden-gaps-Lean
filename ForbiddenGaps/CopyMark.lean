import ForbiddenGaps.CornerWork

/-!
# Tracking a specified left particle

The two sides of the cut distinguish the occurrence even when equal letters
are adjacent. A tag is one exactly for a swap through the marked cut.
-/
namespace Copies
open Words Words.Letter Compartments Gaps Metrics Passage Symmetry
variable {K : Set ℕ} {u v w a b t : Word} {n i j k p f ρ : ℕ}

/-- A word with one specific occurrence of L distinguished. -/
structure Mark where
  left : Word
  right : Word

/-- Forget the mark. -/
def Mark.word (x : Mark) : Word := x.left ++ L :: x.right

/-- Retain the original L and insert ρ more copies at that position. -/
def Mark.expand (x : Mark) (ρ : ℕ) := x.left ++ (List.replicate ρ L ++ L :: x.right)

/-- The number of vacancies preceding the distinguished particle. -/
def Mark.height (x : Mark) := x.left.count o

/-- The one-based particle index, constant during slides. -/
def Mark.rank (x : Mark) := (skeleton x.left).length + 1

/-- Track a transposition on either side of, or across, the marked particle. -/
inductive Move : Mark → Mark → ℕ → Prop
  | before {a b : Word} (t : Word) (e : Swap a b) : Move ⟨a,t⟩ ⟨b,t⟩ 0
  | after {a b : Word} (t : Word) (e : Swap a b) : Move ⟨t,a⟩ ⟨t,b⟩ 0
  | cross (a t : Word) (z : Letter) (d : z ≠ L) : Move ⟨a ++ [z],t⟩ ⟨a,z :: t⟩ 1
  | rev {x y : Mark} {i : ℕ} (e : Move x y i) : Move y x i

variable {x y z : Mark}

/-- The participation indicator is always zero or one. -/
theorem Move.le (e : Move x y i) : i ≤ 1 := by
  induction e <;> simp_all

/-- Forgetting the marked cut gives an ordinary swap. -/
theorem Move.swap (e : Move x y i) : Swap x.word y.word := by
  induction e with
  | before t e => exact Park.swap_suffix e (L :: t)
  | after t e => exact Collar.prepend_swap t (Collar.prepend_swap [L] e)
  | cross a t z d => simpa [Mark.word] using Swap.mk a t z L d
  | rev _ ih => exact ih.symm

/-- Every unmarked transposition can be tracked from any chosen occurrence. -/
theorem track (x : Mark) (e : Swap x.word v) :
    ∃ y i, Move x y i ∧ y.word = v := by
  obtain ⟨a,b⟩ := x
  generalize h₀ : Mark.word ⟨a,b⟩ = u at e
  cases e with
  | mk l r s t ne =>
    change a ++ L :: b = l ++ s :: t :: r at h₀
    rcases List.append_eq_append_iff.mp h₀ with ⟨c,rfl,h⟩ | ⟨c,rfl,h⟩
    · cases c with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨_,_,(Move.cross a r t ne.symm).rev,by simp [Mark.word]⟩
      | cons u c =>
        simp only [List.cons_append,List.cons.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨_,_,Move.after a (Swap.mk c r s t ne),by simp [Mark.word]⟩
    · symm at h
      cases c with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        simp only [List.append_nil]
        exact ⟨_,_,(Move.cross l r t ne.symm).rev,by simp [Mark.word]⟩
      | cons u c =>
        cases c with
        | nil =>
          simp only [List.cons_append,List.nil_append,List.cons.injEq] at h
          obtain ⟨rfl,rfl,rfl⟩ := h
          exact ⟨_,_,Move.cross l _ _ ne,rfl⟩
        | cons v c =>
          simp only [List.cons_append,List.cons.injEq] at h
          obtain ⟨rfl,rfl,rfl⟩ := h
          exact ⟨_,_,Move.before b (Swap.mk l c _ _ ne),by simp [Mark.word]⟩

end Copies
