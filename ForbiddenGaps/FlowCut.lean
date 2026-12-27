import ForbiddenGaps.FlowPrefix

/-!
# Exact ambient additivity with a transferred pile, Paper II, Lemma 4.6
-/
namespace Vacancy
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Park Counting Gaps Slides
variable {x y z : Word} {M i₁ i₂ : ℕ}

/-- Same skeleton and same vacancy count imply equality of content. -/
theorem perm (sk : skeleton u = skeleton v) (ho : u.count o = v.count o) : u.Perm v := by
  apply List.perm_iff_count.mpr
  intro s
  by_cases e : s = o
  · exact e.symm ▸ ho
  rw [← count_skeleton u s e,← count_skeleton v s e,sk]

/-- If d vacancies cross a cut to the right, assign the pile first to
the left window at its target, then to the right window at its source.
The two ambient costs add exactly. -/
theorem split (left : skeleton x = skeleton y) (right : skeleton u = skeleton v)
    (d : ℕ) (hl : x.count o = y.count o + d) (hr : d + u.count o = v.count o) :
    distance Swap (x ++ u) (y ++ v) =
    distance Swap x (y ++ copies o d) + distance Swap (copies o d ++ u) v := by
  have s : skeleton (x ++ u) = skeleton (y ++ v) := by simp [skeleton_append,left,right]
  have h : (x ++ u).count o = (y ++ v).count o := by simp only [List.count_append]; omega
  have len := congrArg List.length left
  have l : x.count o = (y ++ copies o d).count o := by
    rw [List.count_append,show (copies o d).count o = d by simp [copies],hl]
  have r : (copies o d ++ u).count o = v.count o := by
    rw [List.count_append,show (copies o d).count o = d by simp [copies],hr]
  rw [distance_sum s h,distance_sum (by simp [skeleton_append,left]) l,
    distance_sum (by simp [skeleton_append,right]) r,skeleton_append,List.length_append,
    skeleton_append,blanks,List.nil_append,Finset.sum_range_add]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro j hj
    have a := Finset.mem_range.mp hj
    have b : j < (skeleton y).length := by omega
    rw [early a,early b,early b]
  apply Finset.sum_congr rfl
  intro j hj
  have a := Finset.mem_range.mp hj
  have b : j < (skeleton v).length := by rwa [← right]
  rw [late x a,len,late y b,pile d a]
  unfold gap
  omega

/-- Deleting every vacancy leaves a packed skeleton, and adding a
pile at either end accounts for the full original content. -/
theorem clean (w : Word) : skeleton (skeleton w) = skeleton w := by
  induction w with
  | nil => rfl
  | cons x u ih => cases x <;> simp [ih]

/-- The packed skeleton has height zero at every particle. -/
theorem flat (hi : i < (skeleton u).length) : ht (skeleton u) i = 0 := by
  have h := ht_le (u := skeleton u) (i := i) (by rwa [clean])
  rw [List.count_eq_zero.mpr (o_not_mem_skeleton u)] at h
  omega

end Vacancy
