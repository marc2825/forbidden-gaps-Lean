import ForbiddenGaps.BankTransport

/-!
# A quadratic coefficient in the uniform pair bound of Theorem 4.7, Paper II
-/
namespace Bank
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
open Partitioning
variable {d e g C : ℕ}
variable {b₁ b₂ : Word} {N t : ℕ}

/-- This coefficient includes the low-supply cases and the two
access paths as well as all three projection estimates. -/
def coefficient (p : ℕ) := 265188*p^2 + 2569266*p + 5965334

/-- Expanding the reduction gives an explicit degree-two polynomial. -/
theorem expand (p : ℕ) :
    Convoy.total p (transportRate p) = coefficient p := by
  rw [Convoy.total,Stocks.constant,Convoy.access_polynomial,transport_polynomial,coefficient]
  ring

/-- Paper II, Theorem 4.7 with an explicit coefficient. All
populations and lengths are allowed, including the empty word. -/
theorem uniform (hp : 2 ≤ p) (h0 : 0 ∉ K) (mid : p ∉ K) (top : p+1 ∉ K)
    (gu : Main K u) (gv : Main K v) (perm : u.Perm v) :
    distance (edges K) u v ≤ distance Swap u v + coefficient p*u.length := by
  have rules : Rules K p := ⟨h0,mid,top⟩
  rw [← expand]
  exact Convoy.transport_bound rules (right rules hp) (vacancies rules hp) gu gv perm

/-- Uniformity in the exact quantifier order of Theorem 4.7.
Choose the constant before the forbidden set, content and words. -/
theorem theorem_4_7 (p : ℕ) (hp : 2 ≤ p) :
    ∃ d : ℕ, ∀ K : Set ℕ, 0 ∉ K → p ∉ K → p+1 ∉ K →
      ∀ u v : Word, Main K u → Main K v → u.Perm v →
        distance (edges K) u v ≤ distance Swap u v + d*u.length :=
  ⟨coefficient p,fun _ h0 mid top _ _ => uniform hp h0 mid top⟩

/-- The displayed polynomial fits below an absolute multiple of
(p+1)² for every p at least two. No optimality is asserted. -/
theorem coefficient_bound (hp : 2 ≤ p) :
    coefficient p ≤ 1352000*(p+1)^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp
  unfold coefficient
  nlinarith [Nat.zero_le (k^2)]

/-- The quadratic dependence improves the cubic allowance in the
sketch at the end of Appendix B. -/
theorem quadratic_coefficient (hp : 2 ≤ p) (h0 : 0 ∉ K)
    (mid : p ∉ K) (top : p+1 ∉ K) (gu : Main K u) (gv : Main K v) (perm : u.Perm v) :
    distance (edges K) u v ≤ distance Swap u v + 1352000*(p+1)^2*u.length :=
  (uniform hp h0 mid top gu gv perm).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (coefficient_bound hp)) _)

end Bank
