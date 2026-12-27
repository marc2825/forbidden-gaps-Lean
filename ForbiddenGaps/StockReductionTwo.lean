import ForbiddenGaps.StockAccess

/-!
# Reduction to two transport estimates, Paper II, Theorem 4.7
-/
namespace Convoy
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Park Counting
variable {x y z d : Word} {j₁ j₂ l₁ r₁ m M : ℕ}

/-- The coefficient left after substituting the actual access
and minority estimates in the reduction to transport. -/
def total (p C : ℕ) := Stocks.constant p ((24*p+380)*(2*p+24)) (accessRate p) C

/-- Only the two fixed-projection transport estimates remain
for a rule allowing 0, p and p+1. Neither estimate is an axiom. -/
theorem transport_bound {C : ℕ} (rules : Rules K p)
    (right : Leg K p C R) (holes : Leg K p C o)
    (gu : Main K u) (gv : Main K v) (perm : u.Perm v) :
    distance (edges K) u v ≤ distance Swap u v + total p C*u.length :=
  Stocks.reduction rules.zero (minority rules)
    (lemma_4_4 rules.zero rules.middle rules.high) right holes gu gv perm

/-- Paper II, Theorem 4.7, conditional only on the R and vacancy
cases of Lemma 4.6. One constant must work for all additional
allowed gaps for the given p. -/
theorem reduce_4_7 (p : ℕ) (hp : 2 ≤ p)
    (inputs : ∃ C : ℕ, ∀ K : Set ℕ, 0 ∉ K → p ∉ K → p+1 ∉ K →
      Leg K p C R ∧ Leg K p C o) :
    ∃ d : ℕ, ∀ K : Set ℕ, 0 ∉ K → p ∉ K → p+1 ∉ K →
      ∀ u v : Word, Main K u → Main K v → u.Perm v →
        distance (edges K) u v ≤ distance Swap u v + d*u.length := by
  obtain ⟨C,h⟩ := inputs
  apply Park.reduce_4_7 p hp
  refine ⟨accessRate p,C,?_⟩
  intro K h0 g f
  exact ⟨lemma_4_4 h0 g f,h K h0 g f⟩

end Convoy
