import ForbiddenGaps.Weave
import ForbiddenGaps.Threshold

/-!
# Nonsingleton bands above zero in Paper I

The test for a band minimum uses three consecutive membership queries to K.
It applies even to infinite forbidden sets. A finite upper endpoint, when
present, belongs to the band.
-/
namespace Counting
open Words Words.Letter Gaps Slides Classification Reduction Compartments

variable {K : Set ℕ} {w : Word} {B : Set ℕ} {a b c lo hi x y : ℕ}

/-- Local test for the first value of a nonsingleton band missing zero. -/
def Start (K : Set ℕ) (lo : ℕ) :=
  0 < lo ∧ lo-1 ∈ K ∧ lo ∉ K ∧ lo+1 ∉ K

/-- A valid wall band specified by its minimum. -/
def WallBand (K B : Set ℕ) (lo : ℕ) := Start K lo ∧ B = bandOf K lo

/-- The actual wall vertices of the prescribed content. -/
def WallWord (K : Set ℕ) (a b c : ℕ) (B : Set ℕ) (w : Word) :=
  Content a b c w ∧ Admissible K w ∧ Wall K B w

/-- The proposed minimum belongs to the band. -/
theorem WallBand.first (h : WallBand K B lo) : lo ∈ B := by
  rw [h.2]; exact SameBand.refl h.1.2.2.1

/-- The next value also belongs to the band. -/
theorem WallBand.second (h : WallBand K B lo) : lo+1 ∈ B := by
  rw [h.2]; exact SameBand.of_close h.1.2.2.1 h.1.2.2.2 ⟨by omega,le_rfl⟩

/-- No band entry falls below the proposed minimum. -/
theorem WallBand.le (h : WallBand K B lo) (hx : x ∈ B) : lo ≤ x := by
  have p := h.1.1
  rw [h.2] at hx
  change SameBand K lo x at hx
  by_contra e
  exact hx (lo-1) (by omega) (by omega) h.1.2.1

/-- The local test picks out exactly one representative per band. -/
theorem WallBand.unique (h : WallBand K B lo) (g : WallBand K B hi) : lo = hi :=
  Nat.le_antisymm (h.le g.first) (g.le h.first)

/-- Every gap in the band is allowed and generates this same band. -/
theorem WallBand.at_gap (h : WallBand K B lo) (hx : x ∈ B) :
    x ∉ K ∧ B = bandOf K x := by
  rw [h.2] at hx
  change SameBand K lo x at hx
  exact ⟨hx x (by omega) (by omega),h.2.trans (band_eq hx)⟩

/-- Nonsingleton bands excluding zero always have the indicated local form. -/
theorem band_start (present : x ∉ K) (e : B = bandOf K x)
    (zero : 0 ∉ B) (room : ∃ i j, i ∈ B ∧ j ∈ B ∧ i ≠ j) :
    ∃ lo, WallBand K B lo := by
  classical
  obtain ⟨i,j,hi,hj,ne⟩ := room
  have nonempty : ∃ n, n ∈ B := ⟨x,by rw [e]; exact SameBand.refl present⟩
  let z := Nat.find nonempty
  have hz : z ∈ B := Nat.find_spec nonempty
  have minz : ∀ k, k ∈ B → z ≤ k := fun _ hk => Nat.find_min' nonempty hk
  have pos : 0 < z := Nat.pos_of_ne_zero fun h => zero (h ▸ hz)
  have bnd : SameBand K x z := by rw [e] at hz; exact hz
  have good := bnd z (by omega) (by omega)
  have bz := e.trans (band_eq bnd)
  refine ⟨z,⟨pos,?_,good,?_⟩,bz⟩
  · by_contra free
    have mem : z-1 ∈ B := by
      rw [bz]; exact SameBand.of_close good free ⟨by omega,by omega⟩
    have := minz _ mem
    omega
  · have li := minz i hi
    have lj := minz j hj
    rw [bz] at hi hj
    change SameBand K z i at hi
    change SameBand K z j at hj
    by_cases lt : z < i
    · exact hi (z+1) (by omega) (by omega)
    · exact hj (z+1) (by omega) (by omega)

/-- Band membership is downward closed above the minimum. -/
theorem WallBand.interval (h : WallBand K B lo) (hy : y ∈ B)
    (lx : lo ≤ x) (xy : x ≤ y) : x ∈ B := by
  rw [h.2] at hy ⊢
  change SameBand K lo y at hy
  intro k l u
  exact hy k (by omega) (by omega)

/-- Every finite wall band has a largest entry. -/
theorem WallBand.max_exists (h : WallBand K B lo) (fin : B.Finite) :
    ∃ hi, hi ∈ B ∧ ∀ k ∈ B, k ≤ hi := by
  obtain ⟨z,hz,hmax⟩ := Set.Finite.exists_maximalFor id B fin ⟨lo,h.first⟩
  refine ⟨z,hz,fun k hk => ?_⟩
  rcases le_total k z with le | le
  · exact le
  · exact hmax hk le

/-- Every infinite wall band contains the entire tail starting at its minimum. -/
theorem WallBand.infinite (h : WallBand K B lo) (inf : B.Infinite) :
    x ∈ B ↔ lo ≤ x := by
  refine ⟨h.le,fun hx => ?_⟩
  by_contra bad
  apply inf
  apply (Finset.range x).finite_toSet.subset
  intro k hk
  apply Finset.mem_range.mpr
  exact lt_of_not_ge fun ge => bad (h.interval hk hx ge)

end Counting
