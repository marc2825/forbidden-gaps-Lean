import ForbiddenGaps.FlowReady
import ForbiddenGaps.StockReductionTwo

/-!
# Remaining inputs for the uniform excess theorem, Paper II, Theorem 4.7
-/
namespace Vacancy
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Park Counting Gaps Slides
variable {x y z : Word} {M i₁ i₂ : ℕ}

/-- A transport estimate continues to hold with a larger coefficient. -/
theorem relax {X : Letter} (leg : Leg K p i X) (le : i ≤ j) : Leg K p j X := by
  intro u v q h gu gv
  exact (leg q h gu gv).weaken (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)

/-- Only the R leg and preparation for the vacancy cells are
assumptions here. The vacancy transport after preparation is proved,
including the case of arbitrarily many cells. -/
theorem reduce_4_7 (p : ℕ) (hp : 2 ≤ p)
    (inputs : ∃ C A : ℕ, ∀ K : Set ℕ, 0 ∉ K → p ∉ K → p+1 ∉ K →
      Leg K p C R ∧ Prepare K p (4*p+1) A) :
    ∃ d : ℕ, ∀ K : Set ℕ, 0 ∉ K → p ∉ K → p+1 ∉ K →
      ∀ u v : Word, Main K u → Main K v → u.Perm v →
        distance (edges K) u v ≤ distance Swap u v + d*u.length := by
  obtain ⟨C,A,h⟩ := inputs
  apply Convoy.reduce_4_7 p hp
  refine ⟨max C (4*A + 2*rate p (4*p+1)),?_⟩
  intro K h0 g f
  obtain ⟨hr,prep⟩ := h K h0 g f
  exact ⟨relax hr (le_max_left _ _),relax (leg ⟨h0,g,f⟩ prep) (le_max_right _ _)⟩

end Vacancy
