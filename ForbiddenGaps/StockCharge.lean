import ForbiddenGaps.StockChange

/-!
# Adding window costs without charging the whole word at every step
-/
namespace Convoy
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Park Counting
variable {x y z d : Word} {j₁ j₂ l₁ r₁ m M : ℕ}

/-- Per-letter coefficient of the sweep. It is quadratic in p when
the packet size M is linear in p. -/
def charge (p M : ℕ) := 3*fee p M + 135*M*M

/-- In a short part the sum of both quadratic bounds is controlled
by the square of the sum of the two window lengths. -/
theorem short_fees (le : i+j ≤ 3*M) :
    15*i*i + 15*j*j ≤ 135*M*M := by
  calc
    _ ≤ 15*(i+j)*(i+j) := by nlinarith [Nat.zero_le (i*j)]
    _ ≤ 15*(3*M)*(3*M) := Nat.mul_le_mul (Nat.mul_le_mul_left _ le) le
    _ = 135*M*M := by ring

/-- Long parts pay by the minority estimate. A short nonempty
part pays for both windows out of a single quadratic allowance. -/
theorem two_fees (p : ℕ) (pos : 0 < n) (le : i+j ≤ n+2*M) :
    bill p M i + bill p M j ≤ charge p M*n := by
  unfold bill charge
  rw [Nat.add_mul (3*fee p M)]
  rcases le_total M n with h|h
  · apply le_trans (Nat.add_le_add (min_le_left _ _) (min_le_left _ _))
    apply le_trans _ (Nat.le_add_right _ _)
    rw [← Nat.mul_add,Nat.mul_comm 3,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  apply le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _))
  have e := Nat.mul_le_mul_left (135*M*M) pos
  rw [Nat.mul_one] at e
  exact (short_fees (M := M) (by omega)).trans (e.trans (Nat.le_add_left _ _))

/-- A single operation also fits this bound. -/
theorem one_fee (p : ℕ) (pos : 0 < n) (le : i ≤ n+M) :
    bill p M i ≤ charge p M*n := by
  simpa [bill] using two_fees (M := M) (i := i) (j := 0) p pos (by omega)

/-- Divide the requested vacancies between the right and left runs.
The right run contributes as many as it can, up to the request. -/
theorem divide (h : e ≤ i+j) :
    ∃ s t : ℕ, s ≤ j ∧ t ≤ i ∧ e = s+t :=
  ⟨min e j,e-min e j,by omega,by omega,by omega⟩

/-- When a packet is enlarged in two stages, each preceding stage
is no longer than the final packet. -/
theorem monotone (s : Packet K l r j w) (out : Packet K l r k z) (le : j ≤ k) :
    w.length ≤ z.length := by
  rw [s.size,out.size]
  omega

end Convoy
