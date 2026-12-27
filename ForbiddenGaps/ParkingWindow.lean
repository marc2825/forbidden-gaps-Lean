import ForbiddenGaps.ParkingPaths
import ForbiddenGaps.Reflection

/-!
# Main windows with few particles, Paper II, Theorem A.2
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Counting

/-- Main membership is invariant under reflection for arbitrary rules. -/
theorem mirror_main (h : Main K u) : Main K (sigma u) := by
  refine ⟨admissible_sigma.mpr h.1,?_⟩
  rintro (⟨B,g⟩|⟨d,g⟩)
  · have e := wall_sigma g
    rw [sigma_sigma] at e
    exact h.2 (.inl ⟨_,e⟩)
  · have e := jam_sigma g
    rw [sigma_sigma] at e
    exact h.2 (.inr ⟨_,e⟩)

/-- An admissible window ending in L is main. -/
theorem tail_main (g : Admissible K (a ++ [L])) : Main K (a ++ [L]) := by
  have e := admissible_sigma.mpr g
  rw [sigma_append] at e
  have d := mirror_main (TwoLeft.leading_R (t := sigma a) e)
  change Main K (sigma (sigma [L] ++ sigma a)) at d
  rwa [← sigma_append,sigma_sigma] at d

/-- A literal contact witnesses main membership. -/
theorem contact_main (h0 : 0 ∉ K) (g : Admissible K u) (d : Contact u) : Main K u :=
  (main_iff h0 g).mpr (Packing.from_contact h0 g d)

/-- The quadratic diameter budget is at most 15 times the product
of the particle count and the full length, including empty contents. -/
theorem window_algebra (a b c : ℕ) :
    10*b*(a+c) + 18*a*c ≤ 15*(a+c)*(a+b+c) := by
  nlinarith [Nat.zero_le (a*b),Nat.zero_le (b*c),Nat.zero_le (a*c)]

/-- The small-window bound of A.2 for any two main endpoints. -/
theorem window (h0 : 0 ∉ K) (hu : Main K u) (hv : Main K v) (e : u.Perm v) :
    Budget K u v (15*(u.count L + u.count R)*u.length) := by
  have co : Content (u.count L) (u.count o) (u.count R) u := ⟨rfl,rfl,rfl⟩
  have d := Metrics.pair_bound (p := (u,v)) h0 ⟨co,hu,hv,e⟩
  refine ⟨_,?_,(pair_exact h0 hu hv e).1.1⟩
  rw [word_length co]
  exact d.trans (window_algebra _ _ _)

/-- Parking target for a small window. -/
def sorted (u : Word) := south (u.count L) (u.count o) (u.count R)

/-- All R's followed by the L's and vacancies are reachable with
a bound linear in window length at fixed particle count. -/
theorem to_sorted (h0 : 0 ∉ K) (hu : Main K u) :
    Budget K u (sorted u) (15*(u.count L + u.count R)*u.length) := by
  have h : Content (u.count L) (u.count o) (u.count R) u := ⟨rfl,rfl,rfl⟩
  exact window h0 hu (south_main h0 _ _ _) (h.perm (corner_counts _ _ _).2)

/-- Remove a legal right exterior and retain the window's admissibility. -/
theorem prefix_good (h : Admissible K (u ++ v)) : Admissible K u :=
  ((admissible_append _ _).mp h).1

/-- Remove a legal left exterior and retain the window's admissibility. -/
theorem suffix_good (h : Admissible K (u ++ v)) : Admissible K v :=
  ((admissible_append _ _).mp h).2.1

/-- A legal word remains legal after deleting its first letter. -/
theorem tail_good {x : Letter} (h : Admissible K (x :: u)) : Admissible K u :=
  ((admissible_cons _ _).mp h).2

/-- Admissibility at a free right cut. -/
theorem attach (g : Admissible K u) (r : Pile.Right K b) : Admissible K (u ++ b) :=
  (admissible_append _ _).mpr ⟨g,r.1,fun _ z => (r.2 z).elim⟩

/-- The target prefix can be shortened if fewer parked R's are needed. -/
theorem fewer (d : Budget K u (copies R q ++ v) i) (le : h ≤ q) :
    ∃ w, Budget K u (copies R h ++ w) i := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨copies R s ++ v,by rwa [← List.append_assoc,show copies R h ++ copies R s = copies R (h+s) from (List.replicate_add _ _ _).symm]⟩

end Park
