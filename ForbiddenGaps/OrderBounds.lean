import ForbiddenGaps.LowDiameter
import ForbiddenGaps.ExcessLower

/-!
# Explicit lower bounds in the cases of Paper II, Theorem 1.1

Every nonzero band gives a linear lower bound even without the consecutive
pair hypothesis. The upper bounds for general transport are separate.
-/
namespace Metrics
open Classification Slides Words
variable {K : Set ℕ} {s v q n : ℕ} {e δ : ℤ}

/-- An allowed high value forces a finite zero band. Take the first
forbidden value before v, with no regularity assumptions on later bands. -/
theorem find_cut (h0 : 0 ∉ K) (free : v ∉ K) (high : v ∉ bandOf K 0) :
    ∃ s < v, TwoLeft.Cut K s := by
  classical
  have ex : ∃ i, i ∈ K := by
    by_contra h
    exact high (fun i _ _ a => h ⟨i,a⟩)
  let j := Nat.find ex
  have bad : j ∈ K := Nat.find_spec ex
  have before : ∀ i < j, i ∉ K :=
    fun i lt hi => Nat.not_lt.mpr (Nat.find_min' ex hi) lt
  have pos : 0 < j := Nat.pos_of_ne_zero fun r => h0 (r ▸ bad)
  have le : j ≤ v := by
    by_contra g
    exact high (fun i _ hi => before i (by omega))
  have ne : j ≠ v := fun r => free (r ▸ bad)
  exact ⟨j-1,by omega,fun i l => before i (by omega),by rwa [Nat.sub_add_cancel pos]⟩

/-- Paper II 5.1(c) as a bound on E alone. -/
theorem excess_high_band (band : bandOf K 0 = {k | k ≤ s}) (high : s < v) (free : v ∉ K)
    (hq : 1 ≤ q) (m : DiameterExcess K (q+v+2) e) : (q : ℤ) - 2*s ≤ e := by
  have h0 := (TwoLeft.cut_iff.mpr band).1 0 (Nat.zero_le _)
  obtain ⟨_,z⟩ := (excess_exists h0 (q+v+2)).1
  exact (high_excess band high free hq m z).1

/-- When A contains a high value, both excesses are at least n/2 beyond
an explicit threshold depending only on that value. -/
theorem multiple_lower (h0 : 0 ∉ K) (free : v ∉ K) (high : v ∉ bandOf K 0)
    (hn : 6*v+4 ≤ n) (x : DiameterExcess K n e) (z : PairExcess K n δ) :
    (n : ℤ) ≤ 2*e ∧ (n : ℤ) ≤ 2*δ := by
  obtain ⟨s,hv,cut⟩ := find_cut h0 free high
  have eq : n-v-2+v+2 = n := by omega
  have g := excess_high_band (TwoLeft.cut_iff.mp cut) hv free (q := n-v-2)
    (by omega) (eq.symm ▸ x)
  have := excess_order h0 x z
  omega

/-- For a finite initial interval containing one, Delta is at least n
for all n ≥ 2(s+3), while E vanishes at every length. -/
theorem finite_interval (init : TwoRight.Initial K s) (hs : 1 ≤ s) :
    DiameterExcess K n 0 ∧ (2*(s+3) ≤ n → PairExcess K n δ → (n : ℤ) ≤ δ) := by
  have g : InitialInterval K :=
    ⟨(init _).mpr (by omega),(init _).mpr hs,
      fun i h => (init _).mpr (Nat.le_of_succ_le ((init _).mp h))⟩
  refine ⟨interval_excess g n,fun hn z => ?_⟩
  have eq : n-s-3+s+3 = n := by omega
  have := interval_lower init hs (n := n-s-3) (eq.symm ▸ z)
  omega

/-- If the zero band is all of A, then E is identically zero and the
diameter is attained by the two reversed corners. -/
theorem single_band (h0 : 0 ∉ K) (h1 : 1 ∉ K)
    (one : ∀ i, i ∉ K → i ∈ bandOf K 0) :
    (∀ a b c, Diameter K a b c (B a b c)) ∧ (∀ n, DiameterExcess K n 0) := by
  have g : InitialInterval K := ⟨h0,h1,fun i h =>
    (show SameBand K 0 (i+1) from one _ h) i (by omega) (by omega)⟩
  exact ⟨interval_diameter g,interval_excess g⟩

end Metrics
