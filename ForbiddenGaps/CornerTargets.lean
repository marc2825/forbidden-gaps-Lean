import ForbiddenGaps.CornerDiameter

/-!
# Routes to the two opposite corners

This supplies the individual corner estimates used in the manuscript
as well as the argument that chooses between routes via those corners.
-/
namespace Corners
open Words Words.Letter Compartments Gaps Metrics Passage Symmetry
open Packing hiding binary
open Stocks Sweep Classification Park Counting
variable {K : Set ℕ} {u v w t x y s : Word} {a b c n p i j k m q d : ℕ} {e δ : ℤ}

/-- All vacancies are at the right of a packed particle word. -/
theorem finish_fixed (k : o ∉ x) (b : ℕ) : finish (x ++ copies o b) = x ++ copies o b := by
  rw [finish,Few.trailing k,List.count_append,List.count_eq_zero.mpr k,zero_add]
  simp [copies]

/-- Any target already packed to the right costs its ambient distance
plus one linear overhead. -/
theorem right_target (r : Rules K p) (g : Main K u) (e : u.Perm v) (k : finish v = v) :
    Budget K u v (distance Swap u v + overhead p*u.length) := by
  have h := to_finish r g e
  rwa [k] at h

/-- Reflection gives the analogous estimate for a prescribed left-packed target. -/
theorem left_target (r : Rules K p) (g : Main K u) (e : u.Perm v)
    (k : finish (sigma v) = sigma v) :
    Budget K u v (distance Swap u v + overhead p*u.length) := by
  have h := (right_target r (mirror_main g) (reflect_perm e) k).mirror
  rw [sigma_sigma,sigma_sigma,reflect_distance e] at h
  simpa only [sigma,List.length_reverse,List.length_map] using h

/-- Reflection turns the first corner into a right-packed target
with the two species populations interchanged. -/
theorem north_packed (a b c : ℕ) : finish (sigma (north a b c)) = sigma (north a b c) := by
  have clean : o ∉ sigma (copies L a ++ copies R c) := by
    rw [← List.count_eq_zero,count_sigma_o]
    simp [copies,List.count_replicate]
  rw [north,List.append_assoc,sigma_append]
  change finish (sigma (copies L a ++ copies R c) ++ sigma (List.replicate b o)) = _
  rw [sigma_replicate_o]
  exact finish_fixed clean b

/-- The two individual corner estimates in the proof of A.7. -/
theorem to_corners (r : Rules K p) (g : Main K u) (h : Content a b c u) :
    Budget K u (north a b c) (distance Swap u (north a b c) + overhead p*u.length) ∧
    Budget K u (south a b c) (distance Swap u (south a b c) + overhead p*u.length) := by
  obtain ⟨f,k⟩ := corner_counts a b c
  exact ⟨left_target r g (h.perm f) (north_packed a b c),
    right_target r g (h.perm k)
      (finish_fixed (x := copies R c ++ copies L a) (by simp [copies]) b)⟩

/-- The two ambient distances always sum to the full baseline, since
the corners differ by every unlike pair. -/
theorem corner_sum (h : Content a b c u) :
    distance Swap u (north a b c) + distance Swap u (south a b c) = B a b c := by
  obtain ⟨f,k⟩ := corner_counts a b c
  obtain ⟨x,y,s⟩ := routes unrestricted h (fun _ h => h.elim)
  have t := (shortest (h.perm f)).2 _ (x.mono (fun _ _ e => e.2.2))
  have v := (shortest (h.perm k)).2 _ (y.mono (fun _ _ e => e.2.2))
  have d := triangle (h.perm k).symm (h.perm f)
  rw [distance_eq (ambient_corners a b c),symmetric (h.perm k).symm] at d
  omega

/-- The shorter path through the two corners also gives the affine
diameter estimate. This is independent of the binary bound f ≤ ac. -/
theorem through_corner (r : Rules K p) (g : Main K u) (h : Main K v)
    (s : Content a b c u) (t : Content a b c v) :
    Budget K u v (B a b c + 2*overhead p*(a+b+c)) := by
  obtain ⟨l,m⟩ := to_corners r g s
  obtain ⟨x,y⟩ := to_corners r h t
  have f := corner_sum s
  have k := corner_sum t
  rw [word_length s] at l m
  rw [word_length t] at x y
  rw [Nat.mul_assoc 2]
  by_cases d : distance Swap u (north a b c) + distance Swap v (north a b c) ≤ B a b c
  · exact (l.join x.symm).weaken (by omega)
  exact (m.join y.symm).weaken (by omega)

end Corners
