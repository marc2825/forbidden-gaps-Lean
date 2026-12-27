import ForbiddenGaps.BankLarge

/-!
# Transport along each fixed projection in Lemma 4.6, Paper II
-/
namespace Bank
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
open Partitioning
variable {d e g C : ℕ}
variable {b₁ b₂ : Word} {N t : ℕ}

/-- A uniform coefficient for all three projections. -/
def transportRate (p : ℕ) := 4*Partitioning.rate p + 2*rate p (largeRate p)

/-- The right-particle bound has quadratic dependence on p.
The two other projections are covered by the same coefficient. -/
theorem transport_polynomial (p : ℕ) :
    transportRate p = 62136*p^2 + 538754*p + 904826 := by
  rw [transportRate,Partitioning.polynomial]
  unfold rate largeRate stageRate restoreRate shortRate
  ring

/-- The right-particle case of Lemma 4.6 with the large-bank
argument discharged. -/
theorem right (rules : Rules K p) (hp : 2 ≤ p) :
    Leg K p (transportRate p) R :=
  right_leg rules hp (large rules hp)

/-- The vacancy coefficient fits under the joint bound. -/
theorem vacancies (rules : Rules K p) (hp : 2 ≤ p) :
    Leg K p (transportRate p) o := by
  apply Vacancy.relax (vacancy_leg rules hp)
  rw [transport_polynomial,vacancy_polynomial hp]
  omega

/-- Paper II, Lemma 4.6. The same bound applies to all three
letters and does not depend on the rest of the allowed set. -/
theorem lemma_4_6 (hp : 2 ≤ p) (h0 : 0 ∉ K) (mid : p ∉ K) (top : p+1 ∉ K)
    (X : Letter) : Leg K p (transportRate p) X := by
  have rules : Rules K p := ⟨h0,mid,top⟩
  intro u v e
  cases X with
  | L => exact Stocks.left_leg (right rules hp) e
  | R => exact right rules hp e
  | o => exact vacancies rules hp e

/-- Every matching pair of projections yields a legal path between
the wrapped words, with the unwrapped ambient cost paid once. -/
theorem transport (hp : 2 ≤ p) (h0 : 0 ∉ K) (mid : p ∉ K) (top : p+1 ∉ K)
    (eq : u.Perm v) (same : ∃ X : Letter, erase X u = erase X v)
    (gu : Admissible K (wrap p u)) (gv : Admissible K (wrap p v)) :
    Budget K (wrap p u) (wrap p v)
      (distance Swap u v + (62136*p^2 + 538754*p + 904826)*(wrap p u).length) := by
  obtain ⟨X,e⟩ := same
  rw [← transport_polynomial]
  exact lemma_4_6 hp h0 mid top X eq e gu gv

end Bank
