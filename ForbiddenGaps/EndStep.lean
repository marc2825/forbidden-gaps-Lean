import ForbiddenGaps.EndMoves
import ForbiddenGaps.EndSplit

/-!
# One part of the leftward sweep in Paper II, Lemma A.3
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

/-- A suffix still supplies a free right cut when its initial L is
preceded by any word without R. -/
theorem front_free (no : R ∉ a) : first (a ++ L :: b) ≠ some R := by
  rw [first_append]
  cases h : first a with
  | none => simp
  | some x =>
    have : x ≠ R := by
      rintro rfl
      exact no (first_mem h)
    simpa using this

/-- Budget after charging all local overhead to a nonempty part. -/
def sweepRate (p : ℕ) := 7*price p

/-- A mixed part passes Q in two local moves. The factor left behind
is an admissible right exterior for all remaining moves. -/
theorem mixed_move (r : Rules K p) (mix : Mixed u) (g : Admissible K (u ++ Q)) :
    ∃ v, Pile.Right K v ∧ Budget K (u ++ Q) (Q ++ v) (sweepRate p*u.length) := by
  obtain ⟨a,t,b,ha,ht,_,hb,rfl⟩ := mix
  let x := a ++ L :: (t ++ [R])
  let y := a ++ L :: (t ++ [R,R,L])
  let z := L :: R :: b
  have g₀ : Admissible K (x ++ (b ++ Q)) := by simpa [x] using g
  have free : Pile.Left K x := by
    refine ⟨prefix_good g₀,?_⟩
    have e : x = (a ++ L :: t) ++ [R] := by simp [x]
    rw [e,last_append]
    simp [last]
  have d : Budget K (x ++ (b ++ Q)) (y ++ z) (price p*(b ++ Q).length) := by
    simpa [x,y,z] using (block_right r hb).left free
  have g₁ := d.good g₀
  have h := (block_left r ha ht (prefix_good g₁)).right (after_L (suffix_good g₁))
  have res : Budget K ((a ++ L :: (t ++ R :: b)) ++ Q) (Q ++ ((a ++ t) ++ z))
      (price p*(b ++ Q).length + price p*y.length) := by
    simpa [x,y,z] using d.join h
  refine ⟨(a ++ t) ++ z,⟨suffix_good (res.good g),front_free (by simp [ha,ht])⟩,res.weaken ?_⟩
  rw [← Nat.mul_add,sweepRate,Nat.mul_comm 7,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by simp [y,Q]; omega)

/-- A single binary part has a smaller cost than the part budget. -/
theorem pure_cost (r : Rules K p) (no : L ∉ u ∨ R ∉ u) (pos : 0 < u.length)
    (g : Admissible K (u ++ Q)) : Budget K (u ++ Q) (Q ++ u) (sweepRate p*u.length) := by
  apply (pure_move r no g).weaken
  rw [sweepRate,Nat.mul_comm 7,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by simp [Q]; omega)

/-- Every part supplied by the rightmost split leaves a free right
boundary for the recursive path. -/
theorem cross_part (r : Rules K p) (pos : 0 < u.length) (h : R ∉ u ∨ Mixed u)
    (g : Admissible K (u ++ Q)) :
    ∃ v, Pile.Right K v ∧ Budget K (u ++ Q) (Q ++ v) (sweepRate p*u.length) := by
  rcases h with no|mix
  · exact ⟨u,⟨left_good no,fun e => no (first_mem e)⟩,pure_cost r (.inr no) pos g⟩
  exact mixed_move r mix g

end Park
