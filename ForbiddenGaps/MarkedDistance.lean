import ForbiddenGaps.MarkCoordinates

/-!
# Skeleton heights and marked vacancies, Paper II §4
-/
namespace Passage
open Words Words.Letter Compartments Metrics
variable {A X Y : Letter} {u v : Word} {n : ℕ}

/-- The east step records the number of R letters before an L. -/
theorem height_roles : Roles o L R := by
  exact ⟨by decide,by decide,by decide,fun a => by cases a <;> simp⟩

/-- The first coordinate of a mark counts preceding Ls. -/
theorem column_roles : Roles R o L := by
  exact ⟨by decide,by decide,by decide,fun a => by cases a <;> simp⟩

/-- The second coordinate of a mark counts preceding Rs. -/
theorem row_roles : Roles L o R := by
  exact ⟨by decide,by decide,by decide,fun a => by cases a <;> simp⟩

/-- Mark of the (j+1)-st vacancy on the skeleton path. -/
def mark (w : Word) (j : ℕ) := (coord R o L w j,coord L o R w j)

/-- The displacement of one marked vacancy in the taxicab metric. -/
def displacement (x y : ℕ × ℕ) := gap x.1 y.1 + gap x.2 y.2

/-- The paper's coordinates agree with the literal prefix counts. -/
theorem mark_at (p t : Word) : mark (p ++ o :: t) (p.count o) = (p.count L,p.count R) := by
  rw [mark,read_coord column_roles,read_coord row_roles]

/-- Moving past an L reads the height of that east step. -/
theorem height_at (p t : Word) : coord o L R (p ++ L :: t) (p.count L) = p.count R :=
  read_coord height_roles p t

/-- The skeleton distance f is the sum of absolute east-step height differences. -/
theorem skeleton_distance (p : u.Perm v) :
    distance Swap (Gaps.skeleton u) (Gaps.skeleton v) =
      ∑ i ∈ Finset.range (u.count L), gap (coord o L R u i) (coord o L R v i) := by
  simpa only [binary,total,erase_o] using binary_sum height_roles p

/-- Paper II, display before Lemma 4.1. D is the skeleton distance plus the
sum of the taxicab displacements of the matched vacancies. -/
theorem marked_distance (p : u.Perm v) :
    distance Swap u v = distance Swap (Gaps.skeleton u) (Gaps.skeleton v) +
      ∑ j ∈ Finset.range (u.count o), displacement (mark u j) (mark v j) := by
  rw [split_distance p,binary_sum column_roles p,binary_sum row_roles p]
  simp only [binary,erase_o,total,displacement,mark,Finset.sum_add_distrib,Nat.add_assoc]

end Passage
