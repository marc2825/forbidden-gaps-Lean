import ForbiddenGaps.CornerExcess

/-!
# A diameter bound with linear dependence on p

Paper II, Theorem A.7. Combining the cheaper vacancy direction with
the binary skeleton diameter gives the announced unlike-pair baseline.
-/
namespace Corners
open Words Words.Letter Compartments Gaps Metrics Passage Symmetry
open Packing hiding binary
open Stocks Sweep Classification Park Counting
variable {K : Set ℕ} {u v w t x y s : Word} {a b c n p i j k m q d : ℕ} {e δ : ℤ}

/-- Removing the vacancies leaves the same numbers of L and R. -/
theorem sk_content (h : Content a b c u) : Content a 0 c (skeleton u) :=
  ⟨(count_skeleton _ _ (by decide)).trans h.1,List.count_eq_zero.mpr (o_not_mem_skeleton _),
    (count_skeleton _ _ (by decide)).trans h.2.2⟩

/-- The binary skeleton distance f is at most ac. -/
theorem flip_le (h : Content a b c u) (q : u.Perm v) : binary o u v ≤ a*c := by
  rw [Passage.binary,erase_o,erase_o]
  have t := ambient_le (sk_content h) (sk_content (content_step h q))
  simpa [B,Nat.mul_comm c a] using t

/-- The sum f plus the cheaper vacancy charge never exceeds B. -/
theorem baseline_bound (h : Content a b c u) (q : u.Perm v) :
    binary o u v + charge u v ≤ B a b c := by
  have t := charge_le q
  rw [length_skeleton,h.1,h.2.1,h.2.2] at t
  exact (Nat.add_le_add (flip_le h q) t).trans_eq (by unfold B; ring)

/-- Each fixed-content main pair has a legal path at the baseline cost
plus two uniform packing overheads. -/
theorem baseline_route (r : Rules K p) (f : Pair K a b c (u,v)) :
    Budget K u v (B a b c + 2*overhead p*(a+b+c)) := by
  have h : Content a b c u := f.1
  have s := cheaper (u := u) (v := v) r f.2.1 f.2.2.1 f.2.2.2
  rw [word_length h] at s
  exact s.weaken (Nat.add_le_add_right (baseline_bound h f.2.2.2) _)

/-- Affine diameter estimate for all nonnegative p with the required
three allowed lengths. The outer maximum is over actual main pairs. -/
theorem diameter (r : Rules K p) (m : Diameter K a b c d) :
    B a b c ≤ d ∧ d ≤ B a b c + (3744*p+59614)*(a+b+c) := by
  refine ⟨diameter_lower r.zero m,?_⟩
  obtain ⟨⟨u,v⟩,h,rfl⟩ := m.1
  rw [show 3744*p+59614 = 2*overhead p by unfold overhead; omega]
  exact (baseline_route r h).bound

/-- Paper II, Theorem A.7. The constant in the diameter excess is
absolute and multiplies (p+1)n for every content. The proof includes p=0. -/
theorem theorem_A_7 (h0 : 0 ∉ K) (hp : p ∉ K) (hs : p+1 ∉ K)
    (m : Diameter K a b c d) :
    B a b c ≤ d ∧ d ≤ B a b c + 59614*(p+1)*(a+b+c) := by
  obtain ⟨l,h⟩ := diameter ⟨h0,hp,hs⟩ m
  exact ⟨l,h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)⟩

/-- Upper bound after taking the maximum of signed diameter excesses
at length n. -/
theorem excess_upper (r : Rules K p) (m : DiameterExcess K n e) :
    e ≤ (↑((3744*p+59614)*n) : ℤ) := by
  obtain ⟨a,b,c,d,len,h,eq⟩ := m.1
  have t := (diameter r h).2
  rw [len] at t
  omega

/-- When one is forbidden, the chosen pair starts above the zero band.
The threshold is explicit and needs no information about larger gaps. -/
theorem linear_excess (r : Rules K p) (cut : 1 ∈ K) (hn : 6*p+4 ≤ n)
    (m : DiameterExcess K n e) :
    (n : ℤ) ≤ 2*e ∧ e ≤ (↑((3744*p+59614)*n) : ℤ) := by
  have pos : p ≠ 0 := fun h => r.high (by simpa [h] using cut)
  have high : p ∉ bandOf K 0 := by
    intro h
    exact (show Slides.SameBand K 0 p from h) 1 (by omega) (by omega) cut
  obtain ⟨_,y⟩ := (excess_exists r.zero n).1
  exact ⟨(multiple_lower r.zero r.middle high hn m y).1,excess_upper r m⟩

/-- The eventual two-sided estimate holds for every rule with one
forbidden and at least one consecutive allowed pair, as in Theorem A.7. -/
theorem linear_order (h0 : 0 ∉ K) (h1 : 1 ∈ K) (pair : ∃ p, p ∉ K ∧ p+1 ∉ K) :
    ∃ C N : ℕ, ∀ n ≥ N, ∃ e : ℤ, DiameterExcess K n e ∧
      (n : ℤ) ≤ 2*e ∧ e ≤ ↑(C*n) := by
  obtain ⟨p,hp,hs⟩ := pair
  refine ⟨3744*p+59614,6*p+4,?_⟩
  intro n t
  obtain ⟨e,m⟩ := (excess_exists h0 n).2
  exact ⟨e,m,linear_excess ⟨h0,hp,hs⟩ h1 t m⟩

end Corners
