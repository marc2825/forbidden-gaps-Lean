import ForbiddenGaps.ReflectedRatio
import ForbiddenGaps.BandInterpretation
import ForbiddenGaps.OrderBounds

/-!
# Bounded ambient distance and unbounded stretch (Paper II, Proposition 6.1)
-/
namespace Ratio
open Words Words.Letter Compartments Symmetry Slides Classification Counting Packing
open TwoRight (pad)
variable {K I : Set ℕ} {u w : Word} {s v q n : ℕ}

/-- The paper's two words are wordAt q v 0 and wordAt q s (v-s). -/
def wordAt (q v t : ℕ) : Word := R :: (copies L q ++ pad v (R :: copies o t))

/-- The reflected word is a two-L word with an exterior vacancy run. -/
theorem reflect_at (q v t : ℕ) :
    sigma (wordAt q v t) = pad t (TwoLeft.start v q) := by
  have e : sigma (copies L q) = copies R q := by simp [sigma,copies]
  simp [wordAt,pad,sigma_cons,sigma_append,sigma_replicate_o,copies,TwoLeft.start,
    TwoLeft.rights,show sigma (List.replicate q L) = List.replicate q R from e]

/-- Reflect a path without changing its length. -/
theorem reflect_path {E : Word → Word → Prop} (pres : ∀ x y, E x y → E (sigma x) (sigma y))
    (p : Steps E u w n) : Steps E (sigma u) (sigma w) n := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (pres _ _ e) ih

/-- A distance computed on reflected words is also exact on the original graph. -/
theorem reflect_exact {E : Word → Word → Prop} (pres : ∀ x y, E x y → E (sigma x) (sigma y))
    (p : OneRight.Exact E (sigma u) (sigma w) n) : OneRight.Exact E u w n :=
  ⟨by simpa using reflect_path pres p.1,fun _ t => p.2 _ (reflect_path pres t)⟩

/-- A free final gap and an initial R put each endpoint in the main class. -/
theorem in_main (h0 : 0 ∉ K) (free : v ∉ K) (q t : ℕ) : Main K (wordAt q v t) := by
  have good : Admissible K (sigma (wordAt q v t)) := by
    rw [reflect_at,TwoRight.pad_legal]
    exact TwoLeft.alternating_good h0 free q 0
  exact TwoLeft.leading_R (admissible_sigma.mp good)

/-- It suffices to have an allowed lower gap, its forbidden successor
and an allowed higher gap. They need not be adjacent bands. -/
theorem separated (h0 : 0 ∉ K) (allowed : s ∉ K) (bad : s+1 ∈ K)
    (hi : s < v) (free : v ∉ K) (hq : 1 ≤ q) :
    Main K (wordAt q v 0) ∧ Main K (wordAt q s (v-s)) ∧
    OneRight.Exact Swap (wordAt q v 0) (wordAt q s (v-s)) (v-s) ∧
    OneRight.Exact (Edge (Admissible K)) (wordAt q v 0) (wordAt q s (v-s)) (2*q+(v-s)) := by
  refine ⟨in_main h0 free _ _,in_main h0 allowed _ _,?_,?_⟩
  · apply reflect_exact (fun _ _ sw => swap_sigma sw)
    rw [reflect_at,reflect_at]
    exact TwoLeft.shifted_ambient hi hq
  · apply reflect_exact (fun _ _ e => edge_sigma.mpr e)
    rw [reflect_at,reflect_at]
    exact TwoLeft.shifted_exact h0 allowed bad hi free hq

/-- The first value of a band missing zero has a forbidden predecessor. -/
theorem previous_bad (h : Band K I) (other : I ≠ bandOf K 0) (lo : IsLeast I v) :
    v ∉ K ∧ 0 < v ∧ v-1 ∈ K := by
  obtain ⟨i,ok,rfl⟩ := h
  have mem : SameBand K i v := lo.1
  have good := mem v (by omega) (by omega)
  have pos : 0 < v := Nat.pos_of_ne_zero (fun eq => other (by rw [← eq]; exact band_eq mem))
  refine ⟨good,pos,?_⟩
  by_contra e
  have pv : v-1 ∈ bandOf K i := mem.trans (SameBand.of_close good e (by omega))
  have : v ≤ v-1 := lo.2 pv
  omega

/-- Paper II, Proposition 6.1 with the manuscript's band and predecessor hypotheses. -/
theorem bounded_ambient (h0 : 0 ∉ K) (band : Band K I)
    (other : I ≠ bandOf K 0) (lo : IsLeast I v)
    (prev : IsGreatest {j | j ∉ K ∧ j < v} s) (hq : 1 ≤ q) :
    s+2 ≤ v ∧ Main K (wordAt q v 0) ∧ Main K (wordAt q s (v-s)) ∧
    OneRight.Exact Swap (wordAt q v 0) (wordAt q s (v-s)) (v-s) ∧
    OneRight.Exact (Edge (Admissible K)) (wordAt q v 0) (wordAt q s (v-s)) (2*q+(v-s)) := by
  obtain ⟨free,_,bad⟩ := previous_bad band other lo
  obtain ⟨ok,lt⟩ := prev.1
  have gap : s+2 ≤ v := by
    by_contra g
    rw [show v-1 = s by omega] at bad
    exact ok bad
  refine ⟨gap,separated h0 ok ?_ lt free hq⟩
  by_contra g
  have : s+1 ≤ s := prev.2 ⟨g,by omega⟩
  omega

/-- With any allowed gap outside the zero band, no constant bounds the
ratio on distinct main pairs. The ambient distance is fixed before k varies. -/
theorem unbounded (h0 : 0 ∉ K) (free : v ∉ K) (high : v ∉ bandOf K 0) :
    ∃ d > 0, ∀ k : ℕ, ∃ u w, Main K u ∧ Main K w ∧ u.Perm w ∧
      OneRight.Exact Swap u w d ∧ k*d < Metrics.distance (Metrics.edges K) u w := by
  obtain ⟨s,hi,cut⟩ := Metrics.find_cut h0 free high
  refine ⟨v-s,by omega,fun k => ?_⟩
  obtain ⟨g,h,x,y⟩ := separated h0 (cut.1 s le_rfl) cut.2 hi free
    (show 1 ≤ k*(v-s)+1 by omega)
  have p : Reach (Admissible K) _ _ := y.1.reach
  exact ⟨_,_,g,h,p.perm,x,by rw [Metrics.distance_eq y]; omega⟩

end Ratio
