import ForbiddenGaps.DistanceTransport
import ForbiddenGaps.CornerTargets
import ForbiddenGaps.ThreeReduction

/-!
# Paper II, all three bounded populations and the diameter

The bounded-population estimate stated before Lemma 4.3 follows
uniformly for any of the three small counts, without selecting a
particular bounded species in advance.
-/
namespace PaperII
open Words Words.Letter Compartments Gaps Metrics Classification Counting
variable {K I J : Set ℕ} {u v w : Word} {a b c n m s t p i j k d : ℕ}

/-- Two separate estimates control the same pair. The vacancy
alternative uses only that zero is allowed. -/
theorem alternatives (h0 : 0 ∉ K) (mid : p ∉ K) (high : p+1 ∉ K)
    (g : Main K u) (h : Main K v) (q : u.Perm v) :
    distance (edges K) u v ≤ distance Swap u v +
      min ((24*p+380)*min (u.count L) (u.count R)) (42*u.count o)*u.length := by
  have x := Park.corollary_A_4 h0 mid high g h q
  have y := Few.bounded_vacancies h0 g h q (Nat.le_refl _)
  rcases le_total ((24*p+380)*min (u.count L) (u.count R)) (42*u.count o) with a|a
  · rw [min_eq_left a]
    exact x
  · rw [min_eq_right a]
    exact y

/-- The bounded-population estimate of Section 4, explicitly uniform
over the remaining allowed gaps and over which population is small. -/
theorem bounded_population (h0 : 0 ∉ K) (mid : p ∉ K) (high : p+1 ∉ K)
    (q : Pair K a b c (u,v)) (small : min (min a b) c ≤ m) :
    distance (edges K) u v ≤ distance Swap u v + (24*p+380)*m*(a+b+c) := by
  obtain ⟨con,g,h,e⟩ := q
  have t := alternatives h0 mid high g h e
  change Content a b c u at con
  rw [word_length con,con.1,con.2.1,con.2.2] at t
  refine t.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
  by_cases f : min a c ≤ m
  · exact (min_le_left _ _).trans (Nat.mul_le_mul_left _ f)
  have y : b ≤ m := by omega
  exact (min_le_right _ _).trans (Nat.mul_le_mul (by omega) y)

/-- Theorem A.7 at a fixed content, including existence of the
diameter and the explicit affine coefficient. -/
theorem diameter_at (h0 : 0 ∉ K) (mid : p ∉ K) (high : p+1 ∉ K) (a b c : ℕ) :
    ∃ d, Diameter K a b c d ∧ B a b c ≤ d ∧
      d ≤ B a b c + (3744*p+59614)*(a+b+c) := by
  obtain ⟨d,t⟩ := diameter_exists h0 a b c
  exact ⟨d,t,Corners.diameter ⟨h0,mid,high⟩ t⟩

/-- The nonvacuous uniform estimate for the restricted rule of A.5
also follows from the Section 4 bound, including p=0 and p=1. -/
theorem three_bound (p : ℕ) : Corners.Linear (Corners.three p) (1352000*(p+1)^2) := by
  have free := Corners.three_iff p
  intro u v g h q
  exact theorem_4_7 p ((free _).mpr (.inl rfl)) ((free _).mpr (.inr (.inl rfl)))
    ((free _).mpr (.inr (.inr rfl))) g h q

end PaperII
