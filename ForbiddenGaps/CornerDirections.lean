import ForbiddenGaps.CornerAccess

/-!
# Path bounds in both packing directions

The two input words can be packed independently in the same direction.
Only the ambient distance between their original skeletons is paid.
-/
namespace Corners
open Words Words.Letter Compartments Gaps Metrics Passage Symmetry
open Packing hiding binary
open Stocks Sweep Classification Park Counting
variable {K : Set ℕ} {u v w a b t x y s : Word} {n p i j k m q d : ℕ}

/-- For a prescribed packed target, the legal path costs at most the
ambient distance plus one packing overhead. -/
theorem to_finish (r : Rules K p) (g : Main K u) (e : u.Perm v) :
    Budget K u (finish v) (distance Swap u (finish v) + overhead p*u.length) := by
  rw [arbitrary_finish e]
  exact ((packing_right r g).join (packed_sort r.zero e)).weaken (by omega)

/-- Join two original words via their right-packed representatives. -/
theorem via_right (r : Rules K p) (g : Main K u) (h : Main K v) (e : u.Perm v) :
    Budget K u v (binary o u v + (ahead u + ahead v) + 2*overhead p*u.length) := by
  have q := (to_finish r g e).join (packing_right r h).symm
  rw [arbitrary_finish e,← e.length_eq] at q
  rw [Nat.mul_assoc 2]
  exact q.weaken (by omega)

/-- Mirror the preceding route, paying the complementary vacancy cost. -/
theorem via_left (r : Rules K p) (g : Main K u) (h : Main K v) (e : u.Perm v) :
    Budget K u v (binary o u v + (ahead (sigma u) + ahead (sigma v)) +
      2*overhead p*u.length) := by
  have q := (via_right r (mirror_main g) (mirror_main h) (reflect_perm e)).mirror
  rw [sigma_sigma,sigma_sigma,reflect_flips e] at q
  simpa only [sigma,List.length_reverse,List.length_map] using q

/-- The smaller exact vacancy charge of the two directions. -/
def charge (u v : Word) := min (ahead u + ahead v) (ahead (sigma u) + ahead (sigma v))

/-- The charges of both paths sum to 2bm. -/
theorem charge_sum (e : u.Perm v) :
    (ahead u + ahead v) + (ahead (sigma u) + ahead (sigma v)) =
      2*(u.count o * (skeleton u).length) := by
  rw [Nat.add_add_add_comm,opposite,opposite,← e.count_eq,← (same_particles e).length_eq,two_mul]

/-- The cheaper direction pays at most bm particle-vacancy pairs. -/
theorem charge_le (e : u.Perm v) : charge u v ≤ u.count o * (skeleton u).length := by
  have f := charge_sum e
  unfold charge
  omega

/-- The smaller bound is witnessed by an actual legal path. -/
theorem cheaper (r : Rules K p) (g : Main K u) (h : Main K v) (e : u.Perm v) :
    Budget K u v (binary o u v + charge u v + 2*overhead p*u.length) := by
  unfold charge
  rcases le_total (ahead u + ahead v) (ahead (sigma u) + ahead (sigma v)) with a | a
  · rw [min_eq_left a]; exact via_right r g h e
  rw [min_eq_right a]; exact via_left r g h e

/-- The rightward vacancy charge bounds the mandatory part of the
ambient path even without admissibility. -/
theorem ambient_right (e : u.Perm v) :
    distance Swap u v ≤ binary o u v + (ahead u + ahead v) := by
  have f := (pack_ambient v).1
  have t := triangle (e.trans f) f.symm
  rw [arbitrary_finish e,symmetric f.symm,pack_distance] at t
  omega

/-- The same unrestricted bound holds with the smaller of the two charges. -/
theorem ambient_charge (e : u.Perm v) : distance Swap u v ≤ binary o u v + charge u v := by
  have f := ambient_right e
  have t := ambient_right (reflect_perm e)
  rw [reflect_distance e,reflect_flips e] at t
  unfold charge
  omega

end Corners
