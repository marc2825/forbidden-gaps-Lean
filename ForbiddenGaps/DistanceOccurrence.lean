import ForbiddenGaps.CopyStop

/-!
# Paper II, the occurrence selected in Lemma A.1

The marked position is a stable occurrence of L. Its word and its
ordinal among the left particles uniquely determine the mark, even
when equal adjacent particles occur.
-/
namespace PaperII
open Words Words.Letter Compartments Gaps Metrics Classification Counting
variable {K I J : Set ℕ} {u v w : Word} {a b c n m s t p i j k d : ℕ}

open Copies
variable {x y z : Mark}

/-- The number of L's strictly preceding the mark, starting at zero. -/
def ordinal (x : Mark) := x.left.count L

/-- Adjacent swaps never change the ordinal among equal letters. -/
theorem stable (h : Move x y i) : ordinal x = ordinal y := by
  induction h with
  | before _ e => exact e.count_eq L
  | after => rfl
  | cross a t u ne => simp [ordinal,ne]
  | rev _ ih => exact ih.symm

/-- In a common word, two cuts with the same ordinal cannot have
a nonempty intervening substring, since it would begin with L. -/
theorem unique_mark (w : x.word = y.word) (e : ordinal x = ordinal y) : x = y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  change a ++ L :: b = c ++ L :: d at w
  change a.count L = c.count L at e
  rcases List.append_eq_append_iff.mp w with ⟨u,rfl,h⟩ | ⟨u,rfl,h⟩
  · cases u with
    | nil => simp at h; simp [h]
    | cons z t =>
      have hz : L = z := (List.cons.inj h).1
      subst z
      simp at e
  · cases u with
    | nil => simp at h; simp [h]
    | cons z t =>
      have hz : L = z := (List.cons.inj h).1
      subst z
      simp at e

/-- The indicator in the counting proof detects exactly the swaps
where the marked occurrence changes its physical position. -/
theorem participates (e : Move x y i) :
    i = if x.left.length = y.left.length then 0 else 1 := by
  induction e with
  | before _ h => simp [h.length_eq]
  | after => simp
  | cross => simp
  | rev _ ih => simp only [ih,eq_comm]

/-- Both the new cut and the participation indicator are forced by
the next unmarked word and the old cut. -/
theorem unique_move (h : Move x y i) (t : Move x z j) (e : y.word = z.word) :
    y = z ∧ i = j := by
  have u := unique_mark e ((stable h).symm.trans (stable t))
  subst z
  exact ⟨rfl,(participates h).trans (participates t).symm⟩

end PaperII
