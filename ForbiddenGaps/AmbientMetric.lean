import ForbiddenGaps.StableSort
import ForbiddenGaps.PairMetrics

/-!
# Unrestricted distance and stable inversions, Paper II §§1 and 4
-/
namespace Passage
open Words Words.Letter Compartments
variable {c : ℕ → Letter} {xs ys zs : List ℕ} {u v w : Word} {x y : ℕ}
  {A B C : Letter} {n : ℕ}

open Metrics

/-- Every ambient pair of the same content has a shortest path. -/
theorem shortest (p : u.Perm v) : OneRight.Exact Swap u v (distance Swap u v) := by
  obtain ⟨n,q⟩ := steps_of_reach (swaps_of_perm p [])
  exact exact_of_steps q

/-- Symmetry of the unrestricted distance on a fixed content. -/
theorem symmetric (p : u.Perm v) : distance Swap u v = distance Swap v u := by
  have a := shortest p
  have b := shortest p.symm
  exact le_antisymm (a.2 _ (b.1.reverse (fun _ _ e => e.symm)))
    (b.2 _ (a.1.reverse (fun _ _ e => e.symm)))

/-- Concatenation gives the triangle inequality on words of the same content. -/
theorem triangle (p : u.Perm v) (q : v.Perm w) :
    distance Swap u w ≤ distance Swap u v + distance Swap v w :=
  (shortest (p.trans q)).2 _ ((shortest p).1.join (shortest q).1)

/-- The word at the end of the phase has the same letter counts. -/
theorem Phase.perm (p : Phase c A xs ys n) (s : Stable c xs) :
    (xs.map c).Perm (ys.map c) := (p.data s).1.map _

/-- A phase length is an upper bound on ambient distance. -/
theorem Phase.upper (p : Phase c A xs ys n) :
    distance Swap (xs.map c) (ys.map c) ≤ n := by
  have q := p.path.mono (F := Swap) (fun _ _ e => e.swap)
  exact (exact_of_steps q).2 n q

/-- The exact ambient distance for any stable labeling and ordered target.
All paths are allowed in the lower bound. -/
theorem exact_inversions (s : Stable c xs) (p : xs.Perm ys) (ord : ys.Pairwise (· ≤ ·)) :
    OneRight.Exact Swap (xs.map c) (ys.map c) (inv xs) := by
  obtain ⟨a,b,i,j,k,f,g,h,d⟩ := three_phases s p ord
  have walk := (f.path.mono (F := Swap) (fun _ _ e => e.swap)).join
    (g.path.mono (F := Swap) (fun _ _ e => e.swap))
  exact ⟨d ▸ walk.join (h.path.mono (F := Swap) (fun _ _ e => e.swap)),
    fun _ q => ambient_lower q s p ord⟩

/-- Stable labeling in the paper's canonical target positions realizes D. -/
theorem stable_distance (p : u.Perm v) :
    ∃ xs, xs.Perm (target v) ∧ Stable (color v) xs ∧ xs.map (color v) = u ∧
      distance Swap u v = inv xs := by
  obtain ⟨xs,⟨perm,s,m⟩,_⟩ := labeling p
  have e := distance_eq (exact_inversions s perm (ordered_target v))
  rw [m,read_target] at e
  exact ⟨xs,perm,s,m,e⟩

end Passage
