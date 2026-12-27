import ForbiddenGaps.DensityLimit
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Real-valued densities, Paper I

Use the ordinary topology on the reals and the filter at infinity on ℕ.
No growth, monotonicity, or convergence of the particle counts is assumed.
-/
namespace PaperI
open Counting Filter Topology

/-- The integer test in the counting argument is equivalent to convergence
of the actual fraction to zero for arbitrary positive denominators. -/
theorem ratio_limit {x y : ℕ → ℕ} (p : ∀ i, 0 < y i) :
    Vanishes x y ↔ Tendsto (fun i => (x i:ℝ) / y i) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε he
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
    obtain ⟨N,f⟩ := h.2 (k+1)
    apply eventually_atTop.2
    refine ⟨N,fun i hi => ?_⟩
    have py : (0:ℝ) < y i := Nat.cast_pos.mpr (p i)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
    apply lt_of_le_of_lt _ hk
    rw [div_le_div_iff₀ py (by positivity),one_mul,mul_comm]
    exact_mod_cast f i hi
  · intro h
    refine ⟨p,fun k => ?_⟩
    obtain ⟨N,f⟩ := eventually_atTop.1 (h (1 / ((k:ℝ)+1)) (by positivity))
    refine ⟨N,fun i hi => ?_⟩
    have py : (0:ℝ) < y i := Nat.cast_pos.mpr (p i)
    have e := f i hi
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),
      div_lt_div_iff₀ py (by positivity),one_mul,mul_comm] at e
    have t : (k+1)*x i < y i := by exact_mod_cast e
    rw [Nat.succ_mul] at t
    omega

/-- The paper's fraction of high allowed values through the vacancy budget. -/
noncomputable def delta (K : Set ℕ) (b : ℕ) : ℝ :=
  ((high K b).card:ℝ) / (b+1:ℕ)

/-- Corollary 4.1, both inequalities on real fractions of actual words. -/
theorem density {K : Set ℕ} {a b c V E : ℕ} (p : Population K a b c V E) :
    let m := a+c
    (m.choose a:ℝ)⁻¹ * delta K b ^ m ≤ (E:ℝ)/V ∧
    (E:ℝ)/V ≤ (min a c:ℕ)* (m:ℝ) * delta K b := by
  obtain ⟨hp,hc,lo,hi⟩ := density_bounds p
  have cp : (0:ℝ) < (a+c).choose a := Nat.cast_pos.mpr hc
  have vp : (0:ℝ) < V := Nat.cast_pos.mpr hp
  have bp : (0:ℝ) < ((b+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  dsimp only [delta]
  constructor
  · rw [div_pow,← div_eq_inv_mul,div_div,mul_comm _ ((a+c).choose a:ℝ),div_le_div_iff₀ (by positivity) vp]
    rw [mul_comm (E:ℝ)]
    exact_mod_cast lo
  · rw [← mul_div_assoc,div_le_div_iff₀ vp bp,mul_comm (E:ℝ)]
    exact_mod_cast hi

/-- Corollary 4.1, the equivalence of limits as written in the manuscript. -/
theorem corollary_4_1 {K : Set ℕ} (h0 : 0 ∉ K) {A B C V E : ℕ → ℕ}
    (p : ∀ i, Population K (A i) (B i) (C i) (V i) (E i)) :
    Tendsto (fun i => (E i:ℝ)/V i) atTop (𝓝 0) ↔
      Tendsto (fun i => delta K (B i) / ((A i+C i:ℕ):ℝ)) atTop (𝓝 0) := by
  have den (i) : 0 < (B i+1)*(A i+C i) :=
    Nat.mul_pos (Nat.succ_pos _) ((p i).left.trans (Nat.le_add_right _ _))
  have e := mass_criterion h0 p
  rw [ratio_limit (fun i => (p i).positive),ratio_limit den] at e
  simpa only [delta,div_div,Nat.cast_mul] using e

end PaperI
