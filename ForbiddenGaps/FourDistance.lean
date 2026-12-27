import ForbiddenGaps.FourCross
import ForbiddenGaps.FourTrail
import ForbiddenGaps.ExcessLower

/-!
# Exact distances for four particles (Paper II, Proposition 6.2)
-/
namespace Four
open Words Words.Letter Compartments Symmetry Classification
open TwoRight (pad pad_zero pad_succ pad_last swap_pre swap_pad)
variable {K : Set ℕ} {s v t n : ℕ} {u w : Word}

open Counting Metrics

/-- The optional final run contributes c vacancies to the content. -/
theorem content_state (t v c : ℕ) : Content 2 (t+v+c) 2 (state t v c) := by
  simp [Content,state,pad,List.count_replicate,Nat.add_assoc]

/-- Paper II, Proposition 6.2. Both distances include an attaining path
and a lower bound on the length of every competing path. -/
theorem four_distances (band : bandOf K 0 = {k | k ≤ s}) (hs : 1 ≤ s)
    (hi : s < v) (free : v ∉ K) (ht : s ≤ t) :
    Main K (state t v 0) ∧ Main K (state (t+v-s) s 0) ∧
    OneRight.Exact Swap (state t v 0) (state (t+v-s) s 0) (v-s) ∧
    OneRight.Exact (Edge (Admissible K)) (state t v 0) (state (t+v-s) s 0)
      (4*t+3*v-5*s+4) := by
  have cut := TwoLeft.cut_iff.mpr band
  exact ⟨main free _ _,main (cut.1 s le_rfl) _ _,ambient hi t,
    ⟨upper cut hs hi free ht,fun _ => lower cut.2 hi ht⟩⟩

/-- The example following Proposition 6.2. With just the forbidden gap 2
the pair excess is at least 4n-22 for every n at least 8. -/
theorem gap_two {δ : ℤ} (hn : 8 ≤ n) (m : PairExcess {2} n δ) :
    4*(n : ℤ)-22 ≤ δ := by
  have cut : TwoLeft.Cut {2} 1 := by
    refine ⟨fun i h => ?_,rfl⟩
    change i ≠ 2
    omega
  obtain ⟨a,b,x,y⟩ := four_distances (TwoLeft.cut_iff.mp cut) le_rfl
    (show 1 < 3 by decide) (by decide) (show 1 ≤ n-7 by omega)
  have p := of_exact (content_state (n-7) 3 0) a b y
  have u := m.witness p (by omega) y x
  omega

end Four
