import ForbiddenGaps.LengthCount
import ForbiddenGaps.SingletonCount
import ForbiddenGaps.ConnectivityEqual

/-!
# The worked example in the extended Paper I

The recursive sums are used only for evaluation. Their correctness refers to
the components of the word graph, for arbitrary content and arbitrary length.
-/
namespace PaperI
open Counting Finset

/-- Only the gap 3 is positively isolated under the two exclusions. -/
theorem iso24 (i : ℕ) : Iso {2,4} i ↔ i = 3 := by
  simp [Iso, Compartments.Isolated]
  omega

/-- The only nonsingleton band away from zero starts at 5. -/
theorem beta24 (b : ℕ) : beta {2,4} b = if 5 ≤ b then 1 else 0 := by
  have e (i : ℕ) : Start {2,4} i ↔ i = 5 := by
    simp [Start]
    omega
  apply (starts_size _ _).unique
  split
  · apply Sized.one 5
    intro i
    rw [e]
    omega
  · apply Sized.empty
    intro i
    rw [e]
    omega

/-- Evaluate the two finite sums in the length formula. -/
def accum (f : ℕ → ℕ) (n : ℕ) : ℕ := ((List.range n).map f).sum

/-- Evaluation implements the ordinary sum over consecutive integers. -/
theorem accum_sum (f : ℕ → ℕ) (n : ℕ) :
    accum f n = ∑ j ∈ range n, f j := sum_eq f n

/-- Component count for fixed content, expressed using ordinary binomials. -/
def n24 (a b c : ℕ) :=
  if a*c = 0 then 1 else 1 + (if 5 ≤ b then 1 else 0) +
    accum (fun j => (b+1-(j+1)*3).choose (j+1)) (min a c)

/-- Specialization of the classification count to gaps 2 and 4. -/
theorem number24 (a b c : ℕ) : number {2,4} a b c = n24 a b c := by
  simp only [number,n24,beta24,accum_sum,jam_singleton iso24]

/-- Coefficient at total length n, summed over all contents. -/
def c24 (n : ℕ) :=
  accum (fun a => accum (fun b => n24 a b (n-a-b)) (n-a+1)) (n+1)

/-- The executable coefficient counts actual components at every length. -/
theorem length24 (n : ℕ) : Sized (LengthComponent {2,4} n) (c24 n) := by
  have h := total_correct (K := {2,4}) (by simp) n
  simp only [total,number24] at h
  simpa only [c24,accum_sum] using h

set_option maxRecDepth 5000 in
/-- Example 4.1 (extended version): eight components at content (2,7,2),
five one-block and one two-block jam parameters, and the first 15 coefficients. -/
theorem example_4_1 :
    Sized (IsComponent {2,4} 2 7 2) 8 ∧
    Sized (Keys {2,4} 0 7) 5 ∧ Sized (Keys {2,4} 1 7) 1 ∧
    (List.range 15).map c24 = [1,3,6,10,15,22,32,47,68,96,132,178,237,313,411] := by
  have h := number_correct (K := {2,4}) (by simp) 2 7 2
  have f := keys_size {2,4} 0 7
  have g := keys_size {2,4} 1 7
  rw [number24] at h
  rw [jam_singleton iso24] at f g
  refine ⟨h,f,g,?_⟩
  decide +kernel

end PaperI
