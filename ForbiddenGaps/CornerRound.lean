import ForbiddenGaps.CornerGuard

/-!
# A complete rightward packing step

A nonempty piece X contributes I(X) plus i times its particle count,
where i is the size of the current pile. Each remaining charge is
linear in the piece length.
-/
namespace Corners
open Words Words.Letter Compartments Gaps Metrics Passage Symmetry
open Packing hiding binary
open Stocks Sweep Classification Park Counting
variable {K : Set ℕ} {u v w a b t x y s : Word} {n p i j k m q d : ℕ}

/-- Replace the next piece while keeping the prefix, the existing
vacancies and the unprocessed suffix fixed. -/
theorem replace_piece (r : Rules K p) (c : o ∉ a) (g : Admissible K x)
    (f : Pile.Right K y) (few : x.count L ≤ 1) (i : ℕ) :
    Budget K (state a i (x ++ y))
      ((a ++ [R]) ++ copies o i ++ skeleton x ++
        (copies o (x.count o) ++ (key ++ y)))
      (ahead x + price p * (key ++ x).length) := by
  have h := ((piece_move r g few).left ((guard_left r.zero c).pad i)).right f
  simpa only [state,finish,List.append_assoc] using h

/-- Translate the pile through the packed particles, merge both vacancy
runs and pass the guard. The translated middle may be empty. -/
theorem pass_pile (r : Rules K p) (c : o ∉ a) (h : o ∉ x)
    (g : Admissible K y) (i j : ℕ) :
    Budget K ((a ++ [R]) ++ copies o i ++ x ++ (copies o j ++ (key ++ y)))
      (state (a ++ x) (i+j) y) (x.length*i + 2*x.length + x.length) := by
  have left := guard_left r.zero c
  have right := (key_right r.zero g).pad j
  have q := Park.cost (Pile.route r.zero left right h i).symm
  have start : Admissible K ((a ++ [R]) ++ copies o i ++ x ++ (copies o j ++ (key ++ y))) :=
    Pile.good r.zero (left.pad i) right h
  have e := q.good start
  have m : copies o i ++ copies o j = copies o (i+j) := List.replicate_append_replicate
  have k : Admissible K (a ++ R :: (x ++ (copies o (i+j) ++ (key ++ y)))) := by
    rw [← m]; simpa only [List.append_assoc,List.cons_append,List.nil_append] using e
  have t := pass r h k
  rw [← m] at t
  unfold state
  rw [← m]
  simp only [List.append_assoc,List.cons_append,List.nil_append] at t q ⊢
  exact q.join t

/-- Advance to the next cut. The prefix grows by exactly the original
skeleton of the piece. The pile grows by its vacancy count. -/
theorem advance (r : Rules K p) (c : o ∉ a) (g : Admissible K x)
    (f : Pile.Right K y) (few : x.count L ≤ 1) (z : 0 < x.length) (i : ℕ) :
    Budget K (state a i (x ++ y)) (state (a ++ skeleton x) (i+x.count o) y)
      (ahead x + (skeleton x).length*i + rate p*x.length) := by
  have s := replace_piece r c g f few i
  have t := pass_pile r c (o_not_mem_skeleton x) f.1 i (x.count o)
  exact (s.join t).weaken (by have := piece_rate p x z; omega)

/-- At the final cut the pile crosses the last contact between free
exteriors and the guard can be left in place. -/
theorem last_piece (h0 : 0 ∉ K) (c : o ∉ a) (i : ℕ) :
    Budget K (state a i []) ((a ++ [R] ++ key) ++ copies o i) (2*i+4) := by
  have q := Park.cost
    (Pile.route h0 (guard_left h0 c) (empty_right K) (u := key) (by decide) i).symm
  simpa only [state,List.append_nil,show key.length = 2 from rfl] using q

end Corners
