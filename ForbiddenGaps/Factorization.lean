import ForbiddenGaps.AmbientMetric

/-!
# The unrestricted factorization, Paper II, Lemma 4.1

The proof sorts stable target labels in three phases. Each leg consists
of actual exchanges of one moving letter with a passive letter.
There is no assumption on forbidden gaps or nonempty populations.
-/
namespace Passage
open Words Words.Letter Compartments
variable {c : ℕ → Letter} {xs ys zs : List ℕ} {u v w : Word} {x y : ℕ}
  {A B C : Letter} {n : ℕ}

open Metrics

/-- The passive projection is constant on each individual moving-letter edge. -/
theorem Moving.fixed (h : Moving A u v) : erase A u = erase A v := by
  obtain ⟨p,t,x,y,_,a,rfl,rfl⟩ := h
  rcases a with rfl|rfl <;> simp [erase,List.filter_cons]

/-- Paths with one active letter preserve content and the passive projection. -/
theorem pass_invariants (p : Steps (Moving A) u v n) : u.Perm v ∧ erase A u = erase A v := by
  induction p with
  | nil => exact ⟨List.Perm.refl _,rfl⟩
  | cons e _ ih => exact ⟨e.swap.perm.trans ih.1,e.fixed.trans ih.2⟩

/-- A three-leg certificate, with every leg shortest even among arbitrary
adjacent swaps. The total length is the ambient distance. -/
def Factor (u v p q : Word) :=
  Steps (Moving R) u p (distance Swap u p) ∧
  Steps (Moving o) p q (distance Swap p q) ∧
  Steps (Moving L) q v (distance Swap q v) ∧
  distance Swap u v = distance Swap u p + distance Swap p q + distance Swap q v

/-- The three-phase inversion-removal path is geodesic on every leg. -/
theorem factor_labels (s : Stable c xs) (perm : xs.Perm ys) (ord : ys.Pairwise (· ≤ ·)) :
    ∃ p q, Factor (xs.map c) (ys.map c) p q := by
  obtain ⟨a,b,i,j,k,f,g,h,d⟩ := three_phases s perm ord
  have t := (f.data s).2.1
  have z := (g.data t).2.1
  have e := distance_eq (exact_inversions s perm ord)
  have l := triangle (f.perm s) (g.perm t)
  have r := triangle ((f.perm s).trans (g.perm t)) (h.perm z)
  have u := f.upper
  have v := g.upper
  have w := h.upper
  refine ⟨a.map c,b.map c,?_,?_,?_,by omega⟩
  · rw [show distance Swap (xs.map c) (a.map c) = i by omega]; exact f.path
  · rw [show distance Swap (a.map c) (b.map c) = j by omega]; exact g.path
  · rw [show distance Swap (b.map c) (ys.map c) = k by omega]; exact h.path

/-- Every same-content pair has the three explicit shortest paths. -/
theorem factor_routes (p : u.Perm v) : ∃ a b, Factor u v a b := by
  obtain ⟨xs,⟨perm,s,m⟩,_⟩ := labeling p
  have h := factor_labels s perm (ordered_target v)
  rwa [m,read_target] at h

/-- Paper II, Lemma 4.1. Deleting R on the first leg and L on the last
preserves the respective projections. The two inner skeletons coincide. -/
theorem unrestricted_factorization (p : u.Perm v) :
    ∃ z₁ z₂, u.Perm z₁ ∧ u.Perm z₂ ∧ erase R u = erase R z₁ ∧
      Gaps.skeleton z₁ = Gaps.skeleton z₂ ∧ erase L z₂ = erase L v ∧
      distance Swap u v =
        distance Swap u z₁ + distance Swap z₁ z₂ + distance Swap z₂ v := by
  obtain ⟨a,b,f,g,h,d⟩ := factor_routes p
  obtain ⟨pa,ea⟩ := pass_invariants f
  obtain ⟨pb,eb⟩ := pass_invariants g
  rw [erase_o,erase_o] at eb
  exact ⟨a,b,pa,pa.trans pb,ea,eb,(pass_invariants h).2,d⟩

end Passage
