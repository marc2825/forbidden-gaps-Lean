import ForbiddenGaps.ConnectivityDensity
import ForbiddenGaps.Sharpness

/-!
# Paper I, Theorem 1.5 in the submission and 1.6 in the full version

The suprema are in ℝ and the approximating family has exactly the
contents and forbidden set specified in the manuscript.
-/
namespace PaperI
open Counting Filter Topology
variable {K : Set ℕ} {a b c m V E : ℕ}

/-- The mass bound in real-valued form, for any certificates of the two counts. -/
theorem mass_bound (h0 : 0 ∉ K) (p : Population K a b c V E) :
    (E:ℝ)/V ≤ 1 / ((max (a+c) (a*c):ℕ):ℝ) := by
  obtain ⟨v,e,cv,ce,hv,hm,h⟩ := main_mass h0 p.left p.right b
  rw [p.vertices.unique cv,p.outside.unique ce]
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hv) (Nat.cast_pos.mpr hm),one_mul,mul_comm]
  exact_mod_cast h

/-- Exceptional fractions for all legal rules and contents at fixed
positive total particle count, with both species present. -/
def fractions (m : ℕ) : Set ℝ := {r | ∃ (K : Set ℕ) (a b c V E : ℕ),
  0 ∉ K ∧ a+c = m ∧ Population K a b c V E ∧ r = (E:ℝ)/V}

/-- The sequence of actual exceptional fractions for K={1}, a=1,
and c=m−1 converges to 1/m as the number of vacancies tends to infinity. -/
theorem sharp_limit (hm : 2 ≤ m) {v e : ℕ → ℕ}
    (counts : ∀ b, Population {1} 1 b (m-1) (v b) (e b)) :
    Tendsto (fun b => (e b:ℝ)/v b) atTop (𝓝 (1 / (m:ℝ))) := by
  have low (b) : m * e b ≤ v b := by
    have g := (counts b).mass_le (by simp)
    rwa [show 1+(m-1) = m by omega] at g
  have h : Vanishes (fun b => v b - m*e b) v := by
    refine ⟨fun b => (counts b).positive,fun k => ?_⟩
    obtain ⟨N,f⟩ := mass_convergence hm k
    refine ⟨N,fun b hb => ?_⟩
    obtain ⟨V,E,cv,ce,_,_,hk⟩ := f b hb
    change k * (v b - m*e b) ≤ v b
    rw [(counts b).vertices.unique cv,(counts b).outside.unique ce]
    exact hk.le
  have z := (ratio_limit (fun b => (counts b).positive)).mp h
  have t := (tendsto_const_nhds (x := (1:ℝ))).sub z
  have mp : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have result := t.div_const (m:ℝ)
  rw [sub_zero] at result
  refine result.congr' (Eventually.of_forall fun b => ?_)
  have vp : (0:ℝ) < v b := Nat.cast_pos.mpr (counts b).positive
  change (1-((v b-m*e b:ℕ):ℝ)/v b) / m = (e b:ℝ)/v b
  rw [Nat.cast_sub (low b),Nat.cast_mul,sub_div (v b:ℝ) _ (v b:ℝ),div_self vp.ne',sub_sub_cancel,
    mul_div_assoc,mul_div_cancel_left₀ _ mp.ne']

/-- The sharp least upper bound and the specific converging family.
This quantifies over forbidden sets too, and does not require finite attainment. -/
theorem sharp_supremum (hm : 2 ≤ m) :
    IsLUB (fractions m) (1/(m:ℝ)) ∧
    ∃ v e : ℕ → ℕ, (∀ b, Population {1} 1 b (m-1) (v b) (e b)) ∧
      Tendsto (fun b => (e b:ℝ)/v b) atTop (𝓝 (1/(m:ℝ))) := by
  have all (b : ℕ) : ∃ v e, Population {1} 1 b (m-1) v e :=
    population_exists _ le_rfl (by omega) b
  obtain ⟨v,good⟩ := Classical.axiomOfChoice all
  obtain ⟨e,spec⟩ := Classical.axiomOfChoice good
  have limit := sharp_limit hm spec
  refine ⟨⟨?_,?_⟩,v,e,spec,limit⟩
  · rintro r ⟨K,a,b,c,V,E,h0,eq,p,rfl⟩
    have h := p.mass_le h0
    rw [eq] at h
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr p.positive)
      (Nat.cast_pos.mpr (by omega : 0 < m)),one_mul,mul_comm]
    exact_mod_cast h
  · intro r hr
    apply le_of_tendsto limit
    exact Eventually.of_forall fun b => hr
      (show (e b:ℝ)/v b ∈ fractions m from ⟨{1},1,b,m-1,v b,e b,by simp,by omega,spec b,rfl⟩)

/-- The mass estimate and both sharpness statements as a single theorem. -/
theorem theorem_1_5 :
    (∀ (K : Set ℕ) (a b c : ℕ), 0 ∉ K → 1 ≤ a → 1 ≤ c →
      ∃ V E, Population K a b c V E ∧ (E:ℝ)/V ≤ 1/((max (a+c) (a*c):ℕ):ℝ)) ∧
    ∀ m : ℕ, 2 ≤ m → IsLUB (fractions m) (1/(m:ℝ)) ∧
      ∃ v e : ℕ → ℕ, (∀ b, Population {1} 1 b (m-1) (v b) (e b)) ∧
        Tendsto (fun b => (e b:ℝ)/v b) atTop (𝓝 (1/(m:ℝ))) := by
  refine ⟨?_,fun _ hm => sharp_supremum hm⟩
  intro K a b c h0 ha hc
  obtain ⟨V,E,p⟩ := population_exists K ha hc b
  exact ⟨V,E,p,mass_bound h0 p⟩

end PaperI
