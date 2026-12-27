import ForbiddenGaps.Factorization
import ForbiddenGaps.PairProjection

/-!
# Skeleton lengths along the factorization, Paper II §4 and Theorem C.3
-/
namespace Passage
open Words Words.Letter Compartments Metrics
variable {A X Y : Letter} {u v : Word} {n : ℕ}

variable {p q w : Word}

/-- Every projected distance obeys the triangle inequality on fixed contents. -/
theorem binary_triangle (A : Letter) (a : u.Perm v) (b : v.Perm w) :
    binary A u w ≤ binary A u v + binary A v w :=
  triangle (a.filter _) (b.filter _)

/-- A geodesic in the ambient graph projects to a shortest skeleton route
after repetitions are removed. -/
theorem skeleton_add (a : u.Perm v) (b : v.Perm w)
    (e : distance Swap u w = distance Swap u v + distance Swap v w) :
    binary o u w = binary o u v + binary o v w := by
  rw [split_distance (a.trans b),split_distance a,split_distance b] at e
  have x := binary_triangle R a b
  have y := binary_triangle L a b
  have z := binary_triangle o a b
  omega

/-- The skeleton lengths of the two outer phases already sum to the
skeleton distance of the endpoints. The middle phase has no flips. -/
theorem Factor.skeleton_sum (h : Factor u v p q) :
    binary o u v = binary o u p + binary o q v := by
  obtain ⟨f,g,k,d⟩ := h
  have x := (pass_invariants f).1
  have y := (pass_invariants g).1
  have z := (pass_invariants k).1
  have t := triangle x y
  have l := triangle (x.trans y) z
  have a := skeleton_add x y (by omega)
  have b := skeleton_add (x.trans y) z (by omega)
  have eq := (pass_invariants g).2
  have zero : binary o p q = 0 := by
    rw [binary,eq]
    exact Nat.eq_zero_of_le_zero ((shortest (List.Perm.refl _)).2 _ (.nil _))
  omega

end Passage
