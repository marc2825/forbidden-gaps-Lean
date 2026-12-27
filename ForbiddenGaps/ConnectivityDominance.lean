import ForbiddenGaps.ConnectivityGain
import ForbiddenGaps.ConnectivityExponent

/-!
# The complete dominance proposition of the full version of Paper I
-/
namespace PaperI
open Counting
variable {K : Set ℕ} {a b c M E : ℕ}

/-- Exponential decay relative to the main population, uniformly in the
forbidden set. The same proof covers n=0 and a floor equal to zero. -/
theorem exponential (h0 : 0 ∉ K) (cm : Sized (Inside K a b c) M)
    (ce : Sized (Outside K a b c) E) {δ : ℝ} (d : 0 < δ)
    (ha : δ*((a+b+c:ℕ):ℝ) ≤ a) (hc : δ*((a+b+c:ℕ):ℝ) ≤ c) :
    (E:ℝ) ≤ 2*((a+b+c:ℕ):ℝ)*(2:ℝ)^(-(δ^((3:ℝ)/2)*((a+b+c:ℕ):ℝ)))*M := by
  obtain ⟨j,h,test,bound⟩ := select_layer d rfl ha hc
  exact round_gain bound (gain h0 cm ce h test)

/-- Full Proposition 1.5. Both counts refer to the original fixed-content
graph, with the binomial and exponential inequalities on the same witnesses. -/
theorem full_proposition_1_5 (h0 : 0 ∉ K) (a b c : ℕ) :
    let n := a+b+c
    ∃ M E, Sized (Inside K a b c) M ∧ Sized (Outside K a b c) E ∧
      E ≤ min a c * n.choose b ∧
      (∀ j ≤ min a c, a.choose j * c.choose j * (n-j).choose b ≤ M) ∧
      ∀ δ : ℝ, 0 < δ → δ*n ≤ a → δ*n ≤ c →
        (E:ℝ) ≤ 2*n*(2:ℝ)^(-(δ^((3:ℝ)/2)*n))*M := by
  obtain ⟨m,e,x,y,f,g⟩ := dominance_counts h0 a b c
  exact ⟨m,e,x,y,f,g,fun _ d l r => exponential h0 x y d l r⟩

end PaperI
