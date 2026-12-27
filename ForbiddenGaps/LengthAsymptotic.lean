import ForbiddenGaps.LengthError
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Paper I, Corollary 1.3(b), asymptotics of component counts

The hypotheses are exactly the allowance of gap zero and the existence
of a positive isolated allowed gap. No finiteness hypothesis is used.
The final statement also covers any sequence certified by actual component
enumerations, independently of the particular formula used to compute it.
-/
namespace ComponentAnalysis
open Counting ComponentSeries
open scoped Topology NNReal ENNReal
variable {K : Set ℕ} {n l : ℕ} {z : ℂ} {r R : ℝ}

open Filter Asymptotics

/-- The normalized counts converge to the positive coefficient C. -/
theorem normalized_limit (h0 : 0 ∉ K) (hr : r ∈ Set.Ioo 0 1) (root : realF K r = 1) :
    Tendsto (fun n => (total K n : ℝ) * r^n) atTop (𝓝 (leading K r)) := by
  obtain ⟨R,lt,_,h⟩ := error_radius h0 hr root
  have z := weighted_zero hr.1 (h r hr.1 lt)
  have e : (fun n => error K r n * r^n) =
      (fun n => (total K n : ℝ) * r^n - leading K r) := by
    funext n
    rw [error, sub_mul, mul_assoc, ← mul_pow, inv_mul_cancel₀ hr.1.ne', one_pow, mul_one]
  rw [e] at z
  simpa only [sub_add_cancel, zero_add] using z.add_const (leading K r)

/-- The ratio of the component count to C times the exponential tends to one. -/
theorem ratio_limit (h0 : 0 ∉ K) (hr : r ∈ Set.Ioo 0 1) (root : realF K r = 1) :
    Tendsto (fun n => (total K n : ℝ) / (leading K r * (r⁻¹)^n)) atTop (𝓝 1) := by
  have p := leading_pos K hr
  have h := (normalized_limit h0 hr root).div_const (leading K r)
  rw [div_self p.ne'] at h
  have e (n : ℕ) : (total K n : ℝ) / (leading K r * (r⁻¹)^n) =
      (total K n : ℝ) * r^n / leading K r := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_pow, inv_inv]
    ring
  simp_rw [e]
  exact h

/-- The manuscript's asymptotic equivalent with the explicit leading constant. -/
theorem equivalent (h0 : 0 ∉ K) (hr : r ∈ Set.Ioo 0 1) (root : realF K r = 1) :
    (fun n => (total K n : ℝ)) ~[atTop] (fun n : ℕ => leading K r * (r⁻¹)^n) := by
  apply (isEquivalent_iff_tendsto_one ?_).mpr
  · exact ratio_limit h0 hr root
  · exact Eventually.of_forall fun n =>
      mul_ne_zero (leading_pos K hr).ne' (pow_ne_zero n (inv_ne_zero hr.1.ne'))

/-- The asymptotic assertion in Paper I, Corollary 1.3(b), including the
unique root, positive derivative, explicit constant and exponential error. -/
theorem asymptotic (h0 : 0 ∉ K) (iso : Iso K l) :
    ∃ ρ : ℝ, ρ ∈ Set.Ioo 0 1 ∧ ρ^3 * realL K ρ = 1 - ρ ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, x^3 * realL K x = 1 - x → x = ρ) ∧
      0 < deriv (realF K) ρ ∧
      (fun n => (total K n : ℝ)) ~[atTop]
        (fun n : ℕ => (1 / (ρ^2 * (1-ρ)^2 * deriv (realF K) ρ)) * (ρ⁻¹)^n) ∧
      ∃ R : ℝ, ρ < R ∧ R < 1 ∧ ∀ s : ℝ, ρ < s → s < R →
        ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, |error K ρ n| ≤ M * (s⁻¹)^n := by
  obtain ⟨ρ,⟨hr,e⟩,unique⟩ := positive_root iso
  have root := (root_iff K ρ).mpr e
  exact ⟨ρ,hr,e,fun x hx eq => unique x ⟨hx,eq⟩,
    lt_of_lt_of_le zero_lt_one (derivative_lower K hr),
    equivalent h0 hr root, exponential_error h0 hr root⟩

/-- The same asymptotic holds for any certified counts of connected
components of the length graphs. Each coefficient is forced by uniqueness. -/
theorem graph_asymptotic (h0 : 0 ∉ K) (iso : Iso K l)
    {c : ℕ → ℕ} (hc : ∀ n, Sized (LengthComponent K n) (c n)) :
    ∃ ρ : ℝ, ρ ∈ Set.Ioo 0 1 ∧ ρ^3 * realL K ρ = 1 - ρ ∧
      (fun n => (c n : ℝ)) ~[atTop] (fun n : ℕ => leading K ρ * (ρ⁻¹)^n) := by
  have eq : c = total K := funext fun n => (hc n).unique (total_correct h0 n)
  obtain ⟨ρ,hr,e,_,_,asym,_⟩ := asymptotic h0 iso
  rw [eq]
  exact ⟨ρ,hr,e,asym⟩

/-- Paper I, Corollary 1.3(b), the central-binomial witness and the
asymptotic statement for a sequence of actual component counts. -/
theorem corollary_1_3b (h0 : 0 ∉ K) (iso : Iso K l) :
    (∀ h : ℕ, 1 ≤ h → ∃ N, Sized (IsComponent K h ((l+2)*h-1) h) N ∧
      (2*h).choose h ≤ N) ∧
    ∃ c : ℕ → ℕ, (∀ n, Sized (LengthComponent K n) (c n)) ∧
      ∃ ρ : ℝ, ρ ∈ Set.Ioo 0 1 ∧ ρ^3 * realL K ρ = 1 - ρ ∧
        (fun n => (c n : ℝ)) ~[atTop] (fun n : ℕ => leading K ρ * (ρ⁻¹)^n) :=
  ⟨fun _ hh => count_lower h0 iso hh, total K, total_correct h0,
    graph_asymptotic h0 iso (total_correct h0)⟩

end ComponentAnalysis
