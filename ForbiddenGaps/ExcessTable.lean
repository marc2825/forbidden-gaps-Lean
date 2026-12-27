import ForbiddenGaps.BankOrders

/-!
# All four rows of Theorem 1.1 with explicit cutoffs, Paper II
-/
namespace ExcessTable
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}

/-- A witness for one of the four conditions in the table.
The second condition uses the entire allowed set, and the third
requires an allowed value outside the band containing zero. -/
def Cases (K : Set ℕ) := K = ∅ ∨
  (∃ s, 1 ≤ s ∧ TwoRight.Initial K s) ∨
  (∃ p m : ℕ, p ∉ K ∧ p+1 ∉ K ∧ m ∉ K ∧ m ∉ bandOf K 0) ∨
  (∀ i : ℕ, i ∉ K → i+1 ∈ K)

/-- Every rule allowing zero falls under the four cases, including
infinite allowed sets with no eventual regularity. -/
theorem exhaustive (h0 : 0 ∉ K) : Cases K := by
  classical
  by_cases bad : ∃ i, i ∈ K
  · by_cases pair : ∃ p : ℕ, p ∉ K ∧ p+1 ∉ K
    · obtain ⟨p,mid,top⟩ := pair
      by_cases high : ∃ m, m ∉ K ∧ m ∉ bandOf K 0
      · obtain ⟨m,h,e⟩ := high
        exact .inr (.inr (.inl ⟨p,m,mid,top,h,e⟩))
      let j := Nat.find bad
      have first : j ∈ K := Nat.find_spec bad
      have pos : 0 < j := Nat.pos_of_ne_zero (fun e => h0 (e ▸ first))
      have below (i : ℕ) (g : i ∉ K) : i < j := by
        by_contra h
        exact high ⟨i,g,fun f => f j (by omega) (by omega) first⟩
      have l := below _ top
      refine .inr (.inl ⟨j-1,by omega,fun i => ⟨fun g => ?_,fun h f => ?_⟩⟩)
      · have := below i g
        omega
      have : j ≤ i := Nat.find_min' bad f
      omega
    exact .inr (.inr (.inr (fun i a => Classical.byContradiction fun b => pair ⟨i,a,b⟩)))
  exact .inl (Set.eq_empty_iff_forall_notMem.mpr (fun i h => bad ⟨i,h⟩))

/-- Paper II, Theorem 1.1 in finite inequalities. Existence of
both maxima and exhaustiveness are part of the statement. Each
nonzero order includes its lower and upper constants and cutoff. -/
theorem theorem_1_1 (h0 : 0 ∉ K) :
    Cases K ∧
    (∀ n, (∃ δ, PairExcess K n δ) ∧ (∃ ε, DiameterExcess K n ε)) ∧
    (K = ∅ → ∀ n, PairExcess K n 0 ∧ DiameterExcess K n 0) ∧
    (∀ s, TwoRight.Initial K s → 1 ≤ s → ∀ n, DiameterExcess K n 0 ∧
      (∀ δ, 2*(s+3) ≤ n → PairExcess K n δ → (n : ℤ) ≤ δ ∧ δ ≤ 12*(n : ℤ))) ∧
    (∀ p m : ℕ, p ∉ K → p+1 ∉ K → m ∉ K → m ∉ bandOf K 0 →
      ∀ n ε δ, 6*m+4 ≤ n → DiameterExcess K n ε → PairExcess K n δ →
        (n : ℤ) ≤ 2*ε ∧ ε ≤ δ ∧ δ ≤ ((1352000*(p+1)^2*n : ℕ) : ℤ)) ∧
    ((∀ i : ℕ, i ∉ K → i+1 ∈ K) → ∀ n ε δ, 3 ≤ n →
      DiameterExcess K n ε → PairExcess K n δ →
        ((n^2 : ℕ) : ℤ) ≤ 16*ε ∧ ε ≤ δ ∧ δ ≤ 9*((n^2 : ℕ) : ℤ)) := by
  refine ⟨exhaustive h0,excess_exists h0,?_,?_,?_,?_⟩
  · rintro rfl
    exact empty_excess
  · intro s init hs n
    exact ⟨(Batch.initial_orders (δ := 0) init hs).1,
      fun _ => (Batch.initial_orders init hs).2⟩
  · intro p m f g l h _ _ _
    exact Bank.multiple_orders h0 f g l h
  intro sep _ _ _
  exact quadratic_orders h0 sep

end ExcessTable
