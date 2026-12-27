import ForbiddenGaps.GapOneBound

/-!
# Paper II, Proposition 4.2 and the linear cases with one allowed
-/
namespace Batch
open Words Words.Letter Gaps Sweep Compartments Metrics Passage Cleaning
open TwoRight (pad pad_succ pad_last)
variable {u v w p q t : Word} {i j k n : ℕ} {x y : Letter}

variable {K : Set ℕ} {s m : ℕ} {e δ : ℤ}

open Classification

/-- Paper II, Theorem C.3 for low endpoints, at the manuscript's stated
slide budget. The counted path contains exactly f particle exchanges. -/
theorem low_twenty (h0 : 0 ∉ K) (h1 : 1 ∉ K)
    (a : LowWord K u) (b : LowWord K v) (p : u.Perm v) :
    ∃ i ≤ distance Swap u v - binary o u v + 20*u.count o,
      Counted K u v i (binary o u v) :=
  Cleaning.low_counts right_batch h0 h1 a b p

/-- All three claims of Proposition 4.2 in one statement. The auxiliary
allowed set is the complement of Metrics.star. -/
theorem proposition_4_2 (h0 : 0 ∉ K) (h1 : 1 ∉ K) :
    (∀ {a b c : ℕ} {u v : Word}, Pair K a b c (u,v) →
      distance (edges K) u v ≤ distance Swap u v + 44*(a+b+c)) ∧
    (∀ {u v : Word}, Admissible star u → Admissible star v → u.Perm v →
      ∃ i ≤ distance Swap u v - binary o u v + 20*u.count o,
        Counted star u v i (binary o u v)) ∧
    ((∀ i, i ∉ K → i ∈ Classification.bandOf K 0) → ∀ a b c,
      Diameter K a b c (B a b c)) :=
  ⟨fun h => Cleaning.main_cost right_batch h0 h1 h,
   fun a b p => Cleaning.star_counts right_batch a b p,
   fun one => (single_band h0 h1 one).1⟩

/-- If the admissible values form one initial band containing 1, the
whole pair can use the twelve-slide allowance without either scan. -/
theorem interval_pair (g : InitialInterval K) (p : PairExcess K n δ) : δ ≤ 12*(n : ℤ) := by
  obtain ⟨⟨u,v⟩,h,rfl⟩ := p.1
  have a : Admissible K u := h.2.1.1
  have b : Admissible K v := h.2.2.1.1
  have uv : u.Perm v := h.2.2.2
  obtain ⟨i,l,r⟩ := (Batch.band_route g a b uv).tight
  have d := (exact_of_steps r.steps).2 _ r.steps
  have f := skeleton_le uv
  have k : u.length = n := h.1
  have z := Counting.three_counts u
  dsimp only
  omega

/-- Theorem 1.1, row 2. Every finite initial interval containing one
has zero diameter excess at every length. Its maximum pair excess is
between n and 12n from the indicated length onward. -/
theorem initial_orders (init : TwoRight.Initial K s) (hs : 1 ≤ s) :
    DiameterExcess K n 0 ∧ (2*(s+3) ≤ n → PairExcess K n δ →
      (n : ℤ) ≤ δ ∧ δ ≤ 12*(n : ℤ)) := by
  have d := finite_interval (n := n) (δ := δ) init hs
  have g : InitialInterval K :=
    ⟨(init _).mpr (Nat.zero_le _),(init _).mpr hs,
      fun i h => (init _).mpr (Nat.le_of_succ_le ((init _).mp h))⟩
  exact ⟨d.1,fun h p => ⟨d.2 h p,interval_pair g p⟩⟩

/-- Theorem 1.1, row 3 when one is allowed. One permitted height outside
the zero band fixes a common threshold for both linear orders. -/
theorem multiple_orders (h0 : 0 ∉ K) (h1 : 1 ∉ K) (free : m ∉ K)
    (high : m ∉ Classification.bandOf K 0) (hn : 6*m+4 ≤ n)
    (a : DiameterExcess K n e) (b : PairExcess K n δ) :
    ((n : ℤ) ≤ 2*e ∧ e ≤ 12*(n : ℤ)) ∧
    ((n : ℤ) ≤ 2*δ ∧ δ ≤ 36*(n : ℤ)) :=
  ⟨linear_diameter h0 h1 free high hn a,
    (multiple_lower h0 free high hn a b).2,pair_bound h0 h1 b⟩

end Batch
