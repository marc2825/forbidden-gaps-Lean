import ForbiddenGaps.QuadraticPath
import ForbiddenGaps.OrderBounds

/-!
# The metric consequences of Paper II 3.2
-/
namespace Metrics
open Words Words.Letter Counting Packing Classification
variable {K : Set ℕ} {a b c n d : ℕ} {u v : Word} {e δ : ℤ}

/-- The stated distance bound to the standard word. -/
theorem standard_bound (h0 : 0 ∉ K) (g : Main K u) (h : Content a b c u) :
    distance (edges K) u (normal u) ≤ 5*b*(a+c)+9*a*c := by
  obtain ⟨i,le,p⟩ := (Sweep.cost h0 g h).path
  exact ((exact_of_steps p).2 i p).trans le

/-- A main pair has a common standard word. Concatenating the two
packing routes gives the uniform upper bound. -/
theorem pair_bound {p : Word × Word} (h0 : 0 ∉ K) (h : Pair K a b c p) :
    distance (edges K) p.1 p.2 ≤ 10*b*(a+c)+18*a*c := by
  have x := Sweep.cost h0 h.2.1 h.1
  have y := Sweep.cost h0 h.2.2.1 (content_step h.1 h.2.2.2)
  rw [← normal_eq h.2.2.2] at y
  obtain ⟨i,le,s⟩ := (x.join y.symm).path
  apply ((exact_of_steps s).2 i s).trans
  exact le.trans_eq (by ring)

/-- Paper II, Theorem 3.2, both fixed-content diameter bounds. -/
theorem diameter_bounds (h0 : 0 ∉ K) (m : Diameter K a b c d) :
    b*(a+c)+a*c ≤ d ∧ d ≤ 10*b*(a+c)+18*a*c := by
  refine ⟨le_trans (le_of_eq ?_) (diameter_lower h0 m),?_⟩
  · unfold B
    ring
  · obtain ⟨p,hp,rfl⟩ := m.1
    exact pair_bound h0 hp

/-- At every length the quadratic bound has an absolute constant. -/
theorem length_upper {p : Word × Word} (h0 : 0 ∉ K) (h : AtLength K n p) :
    distance (edges K) p.1 p.2 ≤ 9*n^2 := by
  let a := p.1.count L
  let b := p.1.count o
  let c := p.1.count R
  have con : Content a b c p.1 := ⟨rfl,rfl,rfl⟩
  have g : Pair K a b c p := ⟨con,h.2⟩
  apply (pair_bound h0 g).trans
  rw [← h.1,word_length con]
  have eq : 9*(a+b+c)^2 = 10*b*(a+c)+18*a*c + (9*(a^2+b^2+c^2)+8*b*(a+c)) := by ring
  rw [eq]
  exact Nat.le_add_right _ _

/-- Theorem 1.1, last row. Explicit constants for both excesses hold
simultaneously for every n at least 3. The maxima exist by excess_exists. -/
theorem quadratic_orders (h0 : 0 ∉ K) (sep : ∀ i, i ∉ K → i+1 ∈ K)
    (hn : 3 ≤ n) (x : DiameterExcess K n e) (y : PairExcess K n δ) :
    ((n^2 : ℕ) : ℤ) ≤ 16*e ∧ e ≤ δ ∧ δ ≤ 9*((n^2 : ℕ) : ℤ) := by
  refine ⟨(quadratic_lower h0 sep hn x y).1,(excess_order h0 x y).2,?_⟩
  obtain ⟨p,hp,rfl⟩ := y.1
  have := length_upper h0 hp
  dsimp only
  omega

end Metrics
