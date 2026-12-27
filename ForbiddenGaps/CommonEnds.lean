import ForbiddenGaps.BatchCoordinates
import ForbiddenGaps.MirrorCost

/-!
# Ambient distance with common end words, Paper II, Theorem 4.7
-/
namespace Stocks
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Gaps Classification

variable {A X Y : Letter}

/-- Prefixing a common word shifts all later coordinates by the same
amount, for any choice of a binary projection. -/
theorem shift (roles : Roles A X Y) (a : Word) (d : i < u.count X) :
    coord A X Y (a ++ u) (a.count X + i) = a.count Y + coord A X Y u i := by
  obtain ⟨s,t,rfl,rfl⟩ := Batch.occurrence d
  rw [← List.append_assoc,← List.count_append,read_coord roles,read_coord roles,List.count_append]

/-- The coordinates of occurrences inside a common prefix agree. -/
theorem same (roles : Roles A X Y) (d : i < a.count X) (u v : Word) :
    coord A X Y (a ++ u) i = coord A X Y (a ++ v) i := by
  obtain ⟨s,t,rfl,rfl⟩ := Batch.occurrence d
  rw [List.append_assoc,List.append_assoc,List.cons_append,List.cons_append,
    read_coord roles,read_coord roles]

/-- A common prefix contributes zero binary distance. -/
theorem prefix_binary (roles : Roles A X Y) (a : Word) (q : u.Perm v) :
    Passage.binary A (a ++ u) (a ++ v) = Passage.binary A u v := by
  rw [binary_sum roles (q.append_left a),binary_sum roles q]
  unfold total
  rw [List.count_append,Finset.sum_range_add]
  have z : (∑ i ∈ Finset.range (a.count X),
      gap (coord A X Y (a ++ u) i) (coord A X Y (a ++ v) i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i h
    rw [same roles (Finset.mem_range.mp h) u v]
    simp [gap]
  rw [z,zero_add]
  apply Finset.sum_congr rfl
  intro i h
  have b := Finset.mem_range.mp h
  rw [shift roles a b,shift roles a (q.count_eq X ▸ b : i < v.count X)]
  unfold gap
  omega

/-- Prepending common letters is an ambient isometry on a fixed content. -/
theorem prepend (a : Word) (q : u.Perm v) :
    distance Swap (a ++ u) (a ++ v) = distance Swap u v := by
  rw [split_distance (q.append_left a),prefix_binary height_roles a q,
    prefix_binary column_roles a q,prefix_binary row_roles a q,← split_distance q]

/-- Appending common letters is also an isometry. -/
theorem append (b : Word) (q : u.Perm v) :
    distance Swap (u ++ b) (v ++ b) = distance Swap u v := by
  rw [← reflect_distance (q.append_right b),sigma_append,sigma_append,
    prepend _ (reflect_perm q),reflect_distance q]

/-- The distance between two words with a common exterior is exactly the
distance of their inner factors. No admissibility hypothesis is needed. -/
theorem isometry (a b : Word) (q : u.Perm v) :
    distance Swap (a ++ u ++ b) (a ++ v ++ b) = distance Swap u v := by
  rw [append _ (q.append_left _),prepend _ q]

/-- Cancel common exteriors from a content equality. -/
theorem cancel (q : (a ++ u ++ b).Perm (a ++ v ++ b)) : u.Perm v := by
  apply List.perm_iff_count.mpr
  intro x
  have z := q.count_eq x
  simp only [List.count_append] at z
  omega

end Stocks
