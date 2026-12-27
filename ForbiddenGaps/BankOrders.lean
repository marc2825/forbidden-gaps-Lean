import ForbiddenGaps.BankUniform
import ForbiddenGaps.LinearGapOne

/-!
# Completing the multiple-band row of Theorem 1.1, Paper II
-/
namespace Bank
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
open Partitioning
variable {d e g C : ℕ}
variable {b₁ b₂ : Word} {N t : ℕ}
variable {ε δ : ℤ}

/-- Maximize the uniform pair estimate over all admissible contents
and endpoints at the given length. The maximum is a signed integer. -/
theorem pair_upper (hp : 2 ≤ p) (h0 : 0 ∉ K)
    (mid : p ∉ K) (top : p+1 ∉ K) (b : PairExcess K n δ) :
    δ ≤ ((coefficient p * n : ℕ) : ℤ) := by
  obtain ⟨⟨u,v⟩,h,rfl⟩ := b.1
  have l : u.length = n := h.1
  have d := uniform hp h0 mid top (u := u) (v := v) h.2.1 h.2.2.1 h.2.2.2
  rw [l] at d
  dsimp only
  omega

/-- Row 3 when the chosen consecutive pair starts at p at least
two. The same threshold works for both maxima. -/
theorem high_orders (hp : 2 ≤ p) (h0 : 0 ∉ K) (mid : p ∉ K) (top : p+1 ∉ K)
    (free : m ∉ K) (high : m ∉ bandOf K 0) (hn : 6*m+4 ≤ n)
    (a : DiameterExcess K n ε) (b : PairExcess K n δ) :
    (n : ℤ) ≤ 2*ε ∧ ε ≤ δ ∧ δ ≤ ((coefficient p * n : ℕ) : ℤ) :=
  ⟨(multiple_lower h0 free high hn a b).1,(excess_order h0 a b).2,
    pair_upper hp h0 mid top b⟩

/-- Paper II, Theorem 1.1, row 3, for any witness p including zero.
The allowed gap outside the zero band may be chosen independently
of the consecutive pair. The estimate is uniform over other gaps. -/
theorem multiple_orders (h0 : 0 ∉ K) (mid : p ∉ K) (top : p+1 ∉ K)
    (free : m ∉ K) (high : m ∉ bandOf K 0) (hn : 6*m+4 ≤ n)
    (a : DiameterExcess K n ε) (b : PairExcess K n δ) :
    (n : ℤ) ≤ 2*ε ∧ ε ≤ δ ∧ δ ≤ ((1352000*(p+1)^2*n : ℕ) : ℤ) := by
  by_cases hp : 2 ≤ p
  · obtain ⟨l,t,y⟩ := high_orders hp h0 mid top free high hn a b
    exact ⟨l,t,y.trans (Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (coefficient_bound hp)))⟩
  have h1 : 1 ∉ K := by
    rcases (by omega : p = 0 ∨ p = 1) with rfl|rfl
    · exact top
    exact mid
  obtain ⟨⟨l,_⟩,_,d⟩ := Batch.multiple_orders h0 h1 free high hn a b
  have z : 36 ≤ 1352000*(p+1)^2 := by
    have : 1 ≤ (p+1)^2 := by nlinarith [Nat.zero_le (p^2)]
    omega
  have := Nat.mul_le_mul_right n z
  exact ⟨l,(excess_order h0 a b).2,by omega⟩

end Bank
