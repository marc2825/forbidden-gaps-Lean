import ForbiddenGaps.SeedMerge

/-!
# Stopping the left merges in Paper II, Lemma A.3
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

namespace Seed
variable {x y z : Word}

/-- Once the contact is followed in the skeleton by another R, at
most two more merges suffice. The index bounds the deficit of L's. -/
theorem repeat_left (r : Rules K p) (cx : Cut x) (ha : R ∉ a)
    (g : Admissible K (x ++ a ++ L :: R :: t)) (h : first t = some R)
    (l : 2 ≤ (x ++ a ++ L :: R :: t).count L) (need : 2 ≤ a.count L+i) :
    Goal K p (x ++ a ++ L :: R :: t) (10+2*i) := by
  induction i generalizing x a t with
  | zero => exact long_runs r ha (by omega) cx.free g h
  | succ i ih =>
    by_cases start : x = []
    · subst x
      exact (at_start r ha g h l).weaken (by omega)
    by_cases many : 2 ≤ a.count L
    · exact (long_runs r ha many cx.free g h).weaken (by omega)
    obtain ⟨y,z,b,cut,nz,gain,hb,d⟩ := merge r cx start (by omega) g
    rw [d.perm.count_eq L] at l
    have e : Goal K p (y ++ z ++ L :: R :: b) (10+2*i) := by
      rcases gain with rfl|more
      · exact (at_start r nz (d.good g) hb l).weaken (by omega)
      exact ih cut nz (d.good g) hb l (by omega)
    exact (d.thenGoal e).weaken (by omega)

/-- When a previous part is present and the left run is short,
a first merge guarantees an adjacent pair of R's. -/
theorem short_merge (r : Rules K p) (cx : Cut x) (ne : x ≠ [])
    (small : a.count L ≤ 1) (g : Admissible K (x ++ a ++ L :: R :: t))
    (l : 2 ≤ (x ++ a ++ L :: R :: t).count L) :
    Goal K p (x ++ a ++ L :: R :: t) 16 := by
  obtain ⟨y,z,b,cut,nz,_,hb,d⟩ := merge r cx ne small g
  rw [d.perm.count_eq L] at l
  exact d.thenGoal (repeat_left (i := 2) r cut nz (d.good g) hb l (by omega))

end Seed

end Park
