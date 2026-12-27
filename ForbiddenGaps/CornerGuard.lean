import ForbiddenGaps.CornerPiece

/-!
# Moving the guard through the packed piece

The distinguished R immediately to the left of the pile crosses the
newly packed particles. Exchanging its role with an equal R costs zero.
-/
namespace Corners
open Words Words.Letter Compartments Gaps Metrics Passage Symmetry
open Packing hiding binary
open Stocks Sweep Classification Park Counting
variable {K : Set ℕ} {u v w a b t x y s : Word} {n p i j k m q d : ℕ}

/-- Appending the distinguished R to a packed prefix gives a free left cut. -/
theorem guard_left (h0 : 0 ∉ K) (c : o ∉ a) : Pile.Left K (a ++ [R]) :=
  ⟨(admissible_of_o_not_mem (by simp [c])).mpr (fun t => (h0 t).elim),by simp [last]⟩

/-- The guard moves one position right through a packed particle.
Sorting RL is legal in every context when zero is allowed. -/
theorem pass_one {z : Letter} (r : Rules K p) (h : z ≠ o)
    (g : Admissible K (a ++ R :: z :: t)) :
    Budget K (a ++ R :: z :: t) (a ++ z :: R :: t) 1 := by
  cases z with
  | L => exact Seed.up r g
  | o => contradiction
  | R => exact (Budget.stay _ _).weaken (by decide)

/-- Move a guard to the end of an arbitrary packed piece. -/
theorem pass (r : Rules K p) (h : o ∉ x)
    (g : Admissible K (a ++ R :: (x ++ t))) :
    Budget K (a ++ R :: (x ++ t)) ((a ++ x) ++ R :: t) x.length := by
  induction x generalizing a with
  | nil => simpa using Budget.stay K (a ++ R :: t)
  | cons z x ih =>
    obtain ⟨hz,hx⟩ := show o ≠ z ∧ o ∉ x from by simpa using h
    have e := pass_one (a := a) (t := x ++ t) r (Ne.symm hz) g
    have m := e.good g
    have f := ih (a := a ++ [z]) hx (by simpa using m)
    simpa [Nat.add_comm] using e.join (by
      simpa only [List.append_assoc,List.singleton_append] using f :
      Budget K (a ++ z :: R :: (x ++ t)) ((a ++ z :: x) ++ R :: t) x.length)

/-- The current state consists of the packed prefix, the guard R,
the existing vacancies, the contact and the remaining suffix. -/
def state (a : Word) (i : ℕ) (w : Word) :=
  a ++ [R] ++ copies o i ++ (key ++ w)

/-- The cost for one nonempty piece, excluding the exact vacancy charges. -/
def rate (p : ℕ) := 3 * price p + 3

/-- The local path uses at most a linear overhead in the piece length. -/
theorem piece_rate (p : ℕ) (x : Word) (z : 0 < x.length) :
    price p * (key ++ x).length + 2 * (skeleton x).length + (skeleton x).length ≤
      rate p * x.length := by
  have h : (skeleton x).length ≤ x.length := by
    have e := finish_length x
    simp [finish,copies] at e
    omega
  have d := Nat.mul_le_mul_left (price p)
    (show (key ++ x).length ≤ 3*x.length by simp [key]; omega)
  rw [rate,Nat.add_mul,Nat.mul_comm 3 (price p),Nat.mul_assoc]
  omega

end Corners
