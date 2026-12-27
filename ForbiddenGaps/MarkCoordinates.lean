import ForbiddenGaps.BinaryCode

/-!
# Coordinates of labeled occurrences in Paper II §4

The index i is zero-based. At a particular occurrence X with prefix p,
the index is the number of Xs in p. Its Y coordinate is the number
of Ys in p. This includes adjacent and repeated vacancy marks.
-/
namespace Passage
open Words Words.Letter Compartments Metrics
variable {A X Y : Letter} {u v : Word} {n : ℕ}

open Slides Gaps

/-- Number of Y letters preceding the (i+1)-st X after deleting A. -/
def coord (A X Y : Letter) (w : Word) (i : ℕ) : ℕ := pre (image A X Y w) (i+1)

/-- The cumulative profile up to a distinguished L is the vacancy count
of its prefix, independently of the suffix. -/
theorem before_L (p t : Word) :
    pre (p ++ L :: t) ((skeleton p).length+1) = p.count o := by
  rw [← pre_length p]
  unfold pre
  apply Finset.sum_congr rfl
  intro i hi
  have lt : i < (gaps p).length := by rw [length_gaps]; exact Finset.mem_range.mp hi
  rw [gz,gz,gaps_append_particle _ _ L (by decide),List.getElem?_append_left lt]

/-- The coordinate reads the original prefix count, before any deletion
or recoding. This identifies heights and both vacancy coordinates. -/
theorem read_coord (r : Roles A X Y) (p t : Word) :
    coord A X Y (p ++ X :: t) (p.count X) = p.count Y := by
  have e : image A X Y (p ++ X :: t) = image A X Y p ++ L :: image A X Y t := by
    simp [image,erase,code,r.ax.symm]
  obtain ⟨s,k⟩ := image_counts r p
  have z := before_L (image A X Y p) (image A X Y t)
  rw [s,List.length_replicate,k] at z
  rwa [coord,e]

/-- A fixed-skeleton ambient certificate in the common path relation. -/
theorem profile_exact (s : skeleton u = skeleton v) (z : u.count o = v.count o) :
    distance Swap u v = PrefixDistance.discrepancy u v := by
  obtain ⟨_,f,h⟩ := PrefixDistance.distance s z
  have path {x y : Word} {n : ℕ} (p : PrefixDistance.Walk x y n) : Steps Swap x y n := by
    induction p with
    | nil => exact .nil _
    | cons e _ ih => exact .cons e ih
  exact distance_eq ⟨path f,fun i w => h i (SlideClasses.as_walk w)⟩

/-- The integer absolute difference between two nonnegative coordinates. -/
def gap (a b : ℕ) := ((a : ℤ) - b).natAbs

/-- Sum of coordinate displacements for all occurrences of X. -/
def total (A X Y : Letter) (u v : Word) :=
  ∑ i ∈ Finset.range (u.count X), gap (coord A X Y u i) (coord A X Y v i)

/-- Each binary distance is its coordinate sum. -/
theorem binary_sum (r : Roles A X Y) (p : u.Perm v) : binary A u v = total A X Y u v := by
  obtain ⟨s,z⟩ := image_counts r u
  obtain ⟨t,k⟩ := image_counts r v
  rw [image_distance r p,profile_exact (by rw [s,t,p.count_eq]) (by rw [z,k,p.count_eq])]
  unfold PrefixDistance.discrepancy total
  rw [s,List.length_replicate]
  generalize u.count X = m
  induction m with
  | zero => simp [Loads.cost]
  | succ m ih =>
    rw [Finset.sum_range_succ,Loads.cost,ih]
    rfl

end Passage
