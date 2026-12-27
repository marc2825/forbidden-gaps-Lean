import ForbiddenGaps.CornerRound

/-!
# Rightward sweep and exact additivity of the vacancy charges

The recursive invariant accounts for both the current pile and every
vacancy still to come. Each vacancy-particle pair is charged once.
-/
namespace Corners
open Words Words.Letter Compartments Gaps Metrics Passage Symmetry
open Packing hiding binary
open Stocks Sweep Classification Park Counting
variable {K : Set ℕ} {u v w a b t x y s : Word} {n p i j k m q d : ℕ}

/-- The total cost remaining at the cut just before X. The last charge
moves the accumulated pile through the final LR. -/
def costToGo (p i : ℕ) (x : Word) :=
  ahead x + (skeleton x).length*i + rate p*x.length + (2*(i+x.count o)+4)

/-- Charge the crossing pairs between pieces at exactly one cut. -/
theorem add_charges (p i : ℕ) (x y : Word) :
    ahead x + (skeleton x).length*i + rate p*x.length + costToGo p (i+x.count o) y =
      costToGo p i (x ++ y) := by
  simp only [costToGo,ahead_cat,skeleton_append,List.length_append,List.count_append]
  ring

/-- Sweep the rest of the word. The original order in the entire suffix
is recovered, and the three auxiliary particles end at its right. -/
theorem sweep {a w : Word} (r : Rules K p) (c : o ∉ a) (i : ℕ) (g : Admissible K w) :
    Budget K (state a i w)
      ((a ++ skeleton w) ++ [R] ++ key ++ copies o (i+w.count o)) (costToGo p i w) := by
  by_cases ne : w = []
  · subst w
    simpa [costToGo,ahead] using last_piece r.zero c i
  obtain ⟨x,y,f,z,few,d⟩ := next_piece ne
  rw [f] at g ⊢
  have h := suffix_good g
  have e := advance r c (prefix_good g) ⟨h,d⟩ few z i
  have k := sweep r (a := a ++ skeleton x) (by simp [c,o_not_mem_skeleton]) (i+x.count o) h
  rw [← add_charges]
  simpa only [skeleton_append,List.append_assoc,List.count_append,Nat.add_assoc] using e.join k
termination_by w.length
decreasing_by rw [f,List.length_append]; omega

/-- The four-particle seed after the initial exchange. -/
def seeded (w : Word) : Word := [L,R,L,R] ++ w

/-- The first R and the LR contact can be restored to their original
positions by exchanging two packed factors. -/
theorem restore (h0 : 0 ∉ K) (w : Word) :
    Budget K (([L] ++ skeleton w) ++ [R] ++ key ++ copies o (w.count o))
      (finish (seeded w)) (3 * (skeleton w).length) := by
  have d := (Park.exchange (skeleton w) [R,L,R]).before [L]
  have c : o ∉ [L] ++ (skeleton w ++ [R,L,R]) := by simp [o_not_mem_skeleton]
  have u := Few.sort h0 c (shortest d.1).1 (w.count o)
  refine ⟨_,d.2,?_⟩
  simpa [finish,seeded,key,List.append_assoc] using u

/-- Packing from a supplied seed, including restoration of the skeleton. -/
theorem with_seed (r : Rules K p) (g : Admissible K w) :
    Budget K (seeded w) (finish (seeded w))
      (ahead (seeded w) + (rate p+6)*(seeded w).length) := by
  have s := sweep r (a := [L]) (by simp) 0 g
  rw [Nat.zero_add] at s
  have h : state [L] 0 w = seeded w := rfl
  rw [h] at s
  apply (s.join (restore r.zero w)).weaken
  have f := finish_length w
  simp [finish,copies] at f
  simp [costToGo,seeded,ahead,Nat.mul_add,Nat.add_mul]
  omega

end Corners
