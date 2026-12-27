import ForbiddenGaps.LengthCount
import ForbiddenGaps.SingletonCount
import ForbiddenGaps.FiniteBands
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Sum

/-!
# Length totals and the largest content class in Paper I, Corollary 1.3

Maxima are taken over all triples at a specified length. In particular, at
length zero the domain contains the single triple (0,0,0).
-/
namespace ContentGrowth
open Counting Words Words.Letter Finset
variable {K : Set ℕ} {a b c n m h j t l : ℕ}

/-- At length n a content is determined by the first two counts. -/
def triangle (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter fun p => p.1 + p.2 ≤ n

/-- Membership in the triangular range is exactly feasibility. -/
theorem in_triangle {p : ℕ × ℕ} : p ∈ triangle n ↔ p.1 + p.2 ≤ n := by
  simp only [triangle, mem_filter, mem_product, mem_range]
  omega

/-- The empty choice of the first two populations is always feasible. -/
theorem triangle_nonempty (n : ℕ) : (triangle n).Nonempty :=
  ⟨(0,0), in_triangle.mpr (Nat.zero_le n)⟩

/-- The largest number of components among contents of length n. -/
noncomputable def peak (K : Set ℕ) (n : ℕ) : ℕ :=
  (triangle n).sup fun p => number K p.1 p.2 (n-p.1-p.2)

/-- Every feasible population triple is bounded by the peak. -/
theorem le_peak (K : Set ℕ) (e : a+b+c = n) : number K a b c ≤ peak K n := by
  have h : (a,b) ∈ triangle n := in_triangle.mpr (by change a+b ≤ n; omega)
  have u := Finset.le_sup (f := fun p : ℕ × ℕ => number K p.1 p.2 (n-p.1-p.2)) h
  rw [show c = n-a-b by omega]
  exact u

/-- A maximizing content exists at each length. -/
theorem attained (K : Set ℕ) (n : ℕ) :
    ∃ a b c, a+b+c = n ∧ number K a b c = peak K n := by
  obtain ⟨⟨i,k⟩,mem,top⟩ := exists_max_image (triangle n)
    (fun p => number K p.1 p.2 (n-p.1-p.2)) (triangle_nonempty n)
  have le : i+k ≤ n := in_triangle.mp mem
  have e : i+k+(n-i-k) = n := by omega
  exact ⟨i,k,n-i-k,e,le_antisymm (le_peak K e) (Finset.sup_le top)⟩

/-- The peak is an attained maximum for actual connected components. -/
theorem peak_correct (h0 : 0 ∉ K) (n : ℕ) :
    (∃ a b c, a+b+c = n ∧ Sized (IsComponent K a b c) (peak K n)) ∧
    (∀ a b c N, a+b+c = n → Sized (IsComponent K a b c) N → N ≤ peak K n) := by
  obtain ⟨i,k,r,e,u⟩ := attained K n
  refine ⟨⟨i,k,r,e,u ▸ number_correct h0 i k r⟩, ?_⟩
  intro a b c N eq cnt
  rw [cnt.unique (number_correct h0 a b c)]
  exact le_peak K eq

/-- The triangular enumeration has exactly binomial(n+2,2) contents. -/
theorem count_contents (n : ℕ) :
    (∑ i ∈ range (n+1), ∑ _k ∈ range (n-i+1), (1 : ℕ)) = (n+2).choose 2 := by
  have r := Finset.sum_range_reflect (fun i => i+1) (n+1)
  have u := Nat.sum_range_add_choose n 1
  simp only [Nat.choose_one_right] at u
  simpa [Nat.add_assoc] using r.trans u

/-- The main component contributes at least one for every content. -/
theorem at_least_one (K : Set ℕ) (a b c : ℕ) : 1 ≤ number K a b c := by
  rw [number]
  split <;> omega

/-- Paper I, Corollary 1.3, the lower bound on the total, including n=0. -/
theorem total_lower (K : Set ℕ) (n : ℕ) : (n+2).choose 2 ≤ total K n := by
  rw [← count_contents, total]
  exact sum_le_sum fun i _ => sum_le_sum fun k _ => at_least_one K i k _

/-- The maximum is at least the mean, with the denominator cleared. -/
theorem total_le_contents_peak (K : Set ℕ) (n : ℕ) :
    total K n ≤ (n+2).choose 2 * peak K n := by
  rw [← count_contents, total, sum_mul]
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  rw [sum_mul]
  apply sum_le_sum
  intro k hk
  rw [mem_range] at hk
  rw [one_mul]
  exact le_peak K (by omega)

/-- A maximizing content contributes one of the nonnegative summands. -/
theorem peak_le_total (K : Set ℕ) (n : ℕ) : peak K n ≤ total K n := by
  obtain ⟨i,k,r,e,u⟩ := attained K n
  rw [← u, show r = n-i-k by omega, total]
  refine le_trans ?_ (summand _ (show i < n+1 by omega))
  exact summand (fun b => number K i b (n-i-b)) (show k < n-i+1 by omega)

end ContentGrowth
