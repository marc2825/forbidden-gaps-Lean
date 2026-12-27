import ForbiddenGaps.ConnectivitySizes
import ForbiddenGaps.ConnectivityBinomial

/-!
# An integer certificate of exponential dominance in full Paper I
-/
namespace PaperI
open Counting
variable {K : Set ℕ} {a b c j M E : ℕ}

/-- A single integer test suffices for the exponential comparison.
The inequality also holds at j=0, with no division by any count. -/
theorem gain (h0 : 0 ∉ K) (cm : Sized (Inside K a b c) M)
    (ce : Sized (Outside K a b c) E) (hj : j ≤ min a c)
    (test : 4*(a+b+c)*(j*j) ≤ a*c*(a+c-j)) :
    2 * 4^j * E ≤ (a+b+c) * M := by
  have l := layer_gain (n := a+b+c) (b := b) (by omega : j ≤ a) (by omega : j ≤ c)
    (by omega) (by rwa [show a+b+c-b-j = a+c-j by omega])
  have small : 2 * min a c ≤ a+b+c := by omega
  calc
    _ ≤ 2 * 4^j * (min a c * (a+b+c).choose b) :=
      Nat.mul_le_mul_left _ (outside_upper ce)
    _ = (2 * min a c) * (4^j * (a+b+c).choose b) := by ring
    _ ≤ _ := Nat.mul_le_mul small (l.trans (inside_lower h0 cm hj))

end PaperI
