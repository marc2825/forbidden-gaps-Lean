import ForbiddenGaps.DistanceBands
import ForbiddenGaps.Ratio
import ForbiddenGaps.FourDistance

/-!
# Signed distances for Sections 5 and 6 of Paper II

The path metrics are the original graph distances, not lower bounds on
a projected state space. Integer arithmetic makes all the subtractions
in the displayed formulas explicit.
-/
namespace PaperII
open Words Words.Letter Compartments Gaps Metrics Classification Counting
variable {K I J : Set ℕ} {u v w : Word} {a b c n m s t p i j k d : ℕ}

/-- The exact distances of Remark 5.2(a), with precisely the local
separation condition in Proposition 5.1(a). -/
theorem proposition_5_1a (h0 : 0 ∉ K) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (sep : ¬ ∃ i : ℕ, i+1 ≤ b ∧ i ∉ K ∧ i+1 ∉ K) :
    let u := OneRight.startWord a b
    let v := OneRight.finishWord a b
    Main K u ∧ Main K v ∧ distance (edges K) u v = 2*a*(b+1) ∧
      distance Swap u v = 2*b := by
  have h : ∀ i, i < b → i ∉ K → i+1 ∈ K := by
    intro i lt ok
    by_contra t
    exact sep ⟨i,lt,ok,t⟩
  obtain ⟨g,k,x,y⟩ := OneRight.one_right_distances a b ha hb h0 h
  exact ⟨g,k,distance_eq x,distance_eq y⟩

/-- Proposition 5.1(b) and Remark 5.2(b), including membership and
the exact signed excess. The construction also includes N=0. -/
theorem proposition_5_1b (h : ∀ i, i ∉ K ↔ i ≤ s) (hs : 1 ≤ s) (N : ℕ) :
    let u := TwoRight.source N s 0
    let v := TwoRight.target N s 0
    Main K u ∧ Main K v ∧ distance Swap u v = N+1 ∧
      distance (edges K) u v = 3*N+1 ∧
      (distance (edges K) u v : ℤ) - distance Swap u v = 2*(N : ℤ) := by
  obtain ⟨g,k⟩ := TwoRight.main_endpoints h N
  obtain ⟨x,y,_⟩ := TwoRight.two_right_distances h hs N
  dsimp only
  refine ⟨g,k,distance_eq y,distance_eq x,?_⟩
  rw [distance_eq x,distance_eq y]
  omega

/-- Proposition 5.1(c). The diameter lower bound is attained as a
maximum at the stated length, even when q−2s is negative. -/
theorem proposition_5_1c (h : bandOf K 0 = {k | k ≤ s})
    (hi : s < m) (ok : m ∉ K) (hq : 1 ≤ n) :
    let u := TwoLeft.start m n
    let v := TwoLeft.finish m n
    Main K u ∧ Main K v ∧ distance (edges K) u v = (m+3)*n+2*(m-s) ∧
      ∃ e, DiameterExcess K (n+m+2) e ∧ (n : ℤ)-2*s ≤ e := by
  have mem : 0 ∈ bandOf K 0 := by rw [h]; exact Nat.zero_le _
  have h0 : 0 ∉ K := mem 0 le_rfl le_rfl
  obtain ⟨g,k,x,_⟩ := TwoLeft.high_pair_distances h hi ok hq
  obtain ⟨e,top⟩ := (excess_exists h0 (n+m+2)).2
  exact ⟨g,k,distance_eq x,e,top,excess_high_band h hi ok hq top⟩

/-- Proposition 6.1 starting with just a band different from B₀.
Both lengths v and v' exist and are fixed before N is chosen. -/
theorem proposition_6_1 (h0 : 0 ∉ K) (h : MaxInterval K I) (ne : I ≠ bandOf K 0) :
    ∃ m s, IsLeast I m ∧ IsGreatest {j | j ∉ K ∧ j < m} s ∧
      s+2 ≤ m ∧ ∀ N : ℕ, 1 ≤ N →
      let u := Ratio.wordAt N m 0
      let v := Ratio.wordAt N s (m-s)
      Main K u ∧ Main K v ∧ (distance Swap u v : ℤ) = (m : ℤ)-s ∧
        (distance (edges K) u v : ℤ) = 2*(N : ℤ)+m-s := by
  obtain ⟨m,first,pos⟩ := band_min h ne
  obtain ⟨s,top⟩ := previous h0 pos
  have gap := (Ratio.bounded_ambient h0 (band_interval.mpr h) ne first top (q := 1) le_rfl).1
  refine ⟨m,s,first,top,gap,?_⟩
  intro N hn
  obtain ⟨_,g,k,x,y⟩ := Ratio.bounded_ambient h0 (band_interval.mpr h) ne first top hn
  dsimp only
  refine ⟨g,k,?_,?_⟩
  · rw [distance_eq x]
    omega
  · rw [distance_eq y]
    omega

/-- Proposition 6.2. The hypothesis t ≥ s and the upper band give
the printed integer formulas, with no truncated differences. -/
theorem proposition_6_2 (h : bandOf K 0 = {k | k ≤ s}) (hs : 1 ≤ s)
    (hi : s < m) (ok : m ∉ K) (ht : s ≤ t) :
    let u := Four.state t m 0
    let v := Four.state (t+m-s) s 0
    Main K u ∧ Main K v ∧ (distance Swap u v : ℤ) = (m : ℤ)-s ∧
      (distance (edges K) u v : ℤ) = 4*(t : ℤ)+3*m-5*s+4 := by
  obtain ⟨g,k,x,y⟩ := Four.four_distances h hs hi ok ht
  dsimp only
  refine ⟨g,k,?_,?_⟩
  · rw [distance_eq x]
    omega
  · rw [distance_eq y]
    omega

end PaperII
