import ForbiddenGaps.CornerDirections

/-!
# Few vacancies with the exact compulsory term

Paper II, Corollary A.8. Both excesses are interpreted using integer
subtraction. The bounds below are uniform in the other allowed lengths.
-/
namespace Corners
open Words Words.Letter Compartments Gaps Metrics Passage Symmetry
open Packing hiding binary
open Stocks Sweep Classification Park Counting
variable {K : Set ℕ} {u v w a b t x y s : Word} {n p i j k m q d : ℕ}

/-- The mandatory number of particle-vacancy swaps, D minus f. -/
noncomputable def mandatory (u v : Word) :=
  distance Swap u v - binary o u v

/-- The two projections retaining vacancies count precisely the
compulsory swaps. In particular the natural subtraction loses nothing. -/
theorem mandatory_eq (e : u.Perm v) :
    mandatory u v = binary R u v + binary L u v := by
  unfold mandatory
  rw [split_distance e]
  omega

/-- Exact subtraction in the signed convention of the paper. -/
theorem mandatory_int (e : u.Perm v) :
    (mandatory u v : ℤ) = (distance Swap u v : ℤ) - binary o u v :=
  Int.ofNat_sub (skeleton_le e)

/-- Each of the two paths pays at least the compulsory particle-vacancy cost. -/
theorem mandatory_le (e : u.Perm v) :
    mandatory u v ≤ charge u v ∧ charge u v ≤ u.count o * (skeleton u).length := by
  have t := ambient_charge e
  exact ⟨by unfold mandatory; omega,charge_le e⟩

/-- Normalize the two access costs to a single absolute constant multiplying p+1. -/
theorem coefficient (p : ℕ) : 2 * overhead p ≤ 59614 * (p+1) := by
  unfold overhead
  omega

/-- The basic uniform bound retains the cheaper of the two packing charges. -/
theorem pair_cost (r : Rules K p) (g : Main K u) (h : Main K v) (e : u.Perm v) :
    distance (edges K) u v ≤ binary o u v + charge u v + 59614*(p+1)*u.length :=
  (cheaper r g h e).bound.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (coefficient _)) _)

/-- A signed bound using the actual cheaper direction, with its smaller
affine coefficient. This is useful when the two inputs favor one side. -/
theorem refined_excess (r : Rules K p) (g : Main K u) (h : Main K v) (e : u.Perm v) :
    (distance (edges K) u v : ℤ) - distance Swap u v ≤
      (charge u v : ℤ) - mandatory u v + ↑((3744*p+59614)*u.length) := by
  have t := (cheaper r g h e).bound
  rw [show 2 * overhead p = 3744*p+59614 by unfold overhead; omega] at t
  rw [mandatory_int e]
  omega

/-- Paper II, Corollary A.8. The original term bm minus the mandatory
vacancy swaps is retained, with absolute constant 59614. -/
theorem corollary_A_8 (h0 : 0 ∉ K) (hp : p ∉ K) (hs : p+1 ∉ K)
    (g : Main K u) (h : Main K v) (e : u.Perm v) :
    (distance (edges K) u v : ℤ) - distance Swap u v ≤
      (↑(u.count o * (skeleton u).length) : ℤ) - mandatory u v +
        ↑(59614*(p+1)*u.length) := by
  have t := pair_cost ⟨h0,hp,hs⟩ g h e
  have z := charge_le e
  rw [mandatory_int e]
  omega

/-- Fixed-content notation with a, b and c as in the statement. -/
theorem at_content {a b c : ℕ} (r : Rules K p) (q : Pair K a b c (u,v)) :
    let D := distance Swap u v
    let f := distance Swap (skeleton u) (skeleton v)
    (distance (edges K) u v : ℤ) - D ≤
      (↑(b*(a+c)) : ℤ) - ((D : ℤ) - f) + ↑(59614*(p+1)*(a+b+c)) := by
  have t : Content a b c u := q.1
  have h := corollary_A_8 r.zero r.middle r.high q.2.1 q.2.2.1 q.2.2.2
  change (distance (edges K) u v : ℤ) - distance Swap u v ≤
    (↑(u.count o * (skeleton u).length) : ℤ) - mandatory u v + ↑(59614*(p+1)*u.length) at h
  rw [mandatory_int q.2.2.2,Passage.binary,erase_o,erase_o,length_skeleton,
    word_length t,t.1,t.2.1,t.2.2] at h
  exact h

end Corners
