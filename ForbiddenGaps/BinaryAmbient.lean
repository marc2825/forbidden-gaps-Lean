import ForbiddenGaps.AmbientMetric
import ForbiddenGaps.LowDiameter

/-!
# Degenerate contents in Paper II, §2.3
-/
namespace Metrics
open Words Words.Letter Counting Classification Compartments
variable {K : Set ℕ} {a b c n : ℕ} {u v : Word}

/-- When a letter is absent, every word of the content is legal. -/
theorem binary_good (h0 : 0 ∉ K) (con : Content a b c u) (miss : a*b*c = 0) :
    Admissible K u := by
  rcases Nat.mul_eq_zero.mp miss with g|g
  · rcases Nat.mul_eq_zero.mp g with l|z
    · exact admissible_of_L_not_mem (List.count_eq_zero.mp (con.1.trans l))
    · exact (admissible_of_o_not_mem (List.count_eq_zero.mp (con.2.1.trans z))).mpr
        (fun h => (h0 h).elim)
  · exact admissible_of_R_not_mem (List.count_eq_zero.mp (con.2.2.trans g))

/-- An unrestricted path in binary content lifts with no extra cost. -/
theorem binary_lift (h0 : 0 ∉ K) (con : Content a b c u) (miss : a*b*c = 0)
    (p : Steps Swap u v n) : Steps (edges K) u v n := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih =>
    have g := content_step con e.perm
    exact .cons ⟨binary_good h0 con miss,binary_good h0 g miss,e⟩ (ih g)

/-- Paper II §2.3. The legal and ambient distances coincide for any
binary content, including zero vacancies and empty words. -/
theorem binary_isometry (h0 : 0 ∉ K) (con : Content a b c u)
    (miss : a*b*c = 0) (p : u.Perm v) :
    distance (edges K) u v = distance Swap u v := by
  have d := Passage.shortest p
  exact distance_eq ⟨binary_lift h0 con miss d.1,fun _ q =>
    d.2 _ (q.mono (fun _ _ e => e.2.2))⟩

end Metrics
