import ForbiddenGaps.BatchCoordinates

/-!
# Exact displacement assigned to a single batch, Paper II C.2
-/
namespace Batch
open Words Words.Letter Packing Metrics Passage
variable {u v w p q t : Word} {i j k n : ℕ} {x y : Letter}

variable {A X : Letter}

/-- Prefix ending at the first letter that is not R. -/
def headBlock (i : ℕ) (x : Letter) : Word := copies R i ++ [x]

/-- An R run contributes no occurrences of X. -/
theorem run_count (r : Roles A X R) (n : ℕ) : (copies R n).count X = 0 := by
  simp [copies,List.count_replicate,r.xy.symm]

/-- The first passive letter contributes either its entire height change
or nothing, according to its species. -/
theorem head_cost (r : Roles A X R) (x : Letter) (j k : ℕ) :
    total A X R (headBlock (j+k) x) (headBlock j x) =
      if x = X then k else 0 := by
  have coord_eq (n : ℕ) : coord A X R (headBlock n X) 0 = n := by
    have d := read_coord r (copies R n) []
    rw [run_count r] at d
    simpa [headBlock,copies] using d
  by_cases e : x = X
  · subst x
    have g : (headBlock (j+k) X).count X = 1 := by
      rw [headBlock,List.count_append,run_count r]; simp
    rw [total,g,Finset.sum_range_one,coord_eq,coord_eq,if_pos rfl]
    unfold gap
    omega
  · have g : (headBlock (j+k) x).count X = 0 := by
      rw [headBlock,List.count_append,run_count r]
      simp [e]
    rw [total,g,Finset.sum_range_zero,if_neg e]

/-- Move the excess k right particles beyond the first passive letter.
The change in total is exactly k for that species and zero for the other. -/
theorem peel (r : Roles A X R) (e : x ≠ R) (cnt : u.count X = v.count X)
    (j k : ℕ) :
    total A X R (copies R (j+k) ++ x :: u) (copies R j ++ x :: v) =
      (if x = X then k else 0) + total A X R (copies R k ++ u) v := by
  have same : (headBlock (j+k) x).count X = (headBlock j x).count X := by
    simp only [headBlock,List.count_append,run_count r]
  have a := split_cost r same cnt
  have b := split_cost (p := copies R k) (q := []) r (by simp [run_count r]) cnt
  have z : total A X R (copies R k) [] = 0 := by rw [total,run_count r,Finset.sum_range_zero]
  rw [z,zero_add,List.nil_append] at b
  have l (i : ℕ) : (headBlock i x).count R = i := by
    simp [headBlock,copies,e]
  rw [head_cost r,l,l] at a
  simp only [headBlock,List.append_assoc,List.singleton_append] at a
  rw [a,b]
  apply congrArg (Nat.add (if x = X then k else 0))
  apply Finset.sum_congr rfl
  intro i _
  simp [copies]
  unfold gap
  omega

end Batch
