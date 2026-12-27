import ForbiddenGaps.DistanceBands
import ForbiddenGaps.Balanced

/-!
# Paper II, Theorem 1.1 with the quantifiers on the constants

An attained signed maximum has order g when g is at most a fixed
multiple of the maximum and the maximum is at most a fixed multiple
of g, eventually. All bounds are in the integers, without rounding.
-/
namespace PaperII
open Words Words.Letter Compartments Gaps Metrics Classification Counting
variable {K I J : Set ℕ} {u v w : Word} {a b c n m s t p i j k d : ℕ}

/-- Two-sided growth with a lower factor 1/L and an upper factor U
from N onward. Attainment prevents vacuous estimates. -/
def Growth (P : ℕ → ℤ → Prop) (g : ℕ → ℕ) (L U N : ℕ) :=
  0 < L ∧ 0 < U ∧ ∀ n ≥ N, (∃ z, P n z) ∧
    ∀ z, P n z → (g n : ℤ) ≤ (L : ℤ)*z ∧ z ≤ ↑U * (g n : ℤ)

/-- When the entire allowed set is an initial interval, only the
threshold depends on the rule. The diameter excess vanishes at all lengths. -/
theorem initial_orders (h0 : 0 ∉ K) (hs : 1 ≤ s) (h : ∀ i, i ∉ K ↔ i ≤ s) :
    Growth (PairExcess K) id 1 12 (2*(s+3)) ∧ ∀ n, DiameterExcess K n 0 := by
  have row := (ExcessTable.theorem_1_1 h0).2.2.2.1 s h hs
  refine ⟨⟨by decide,by decide,fun n hn =>
    ⟨(excess_exists h0 n).1,fun z hz => ?_⟩⟩,fun n => (row n).1⟩
  simpa using (row n).2 z hn hz

/-- In the multiple-band case the constants and threshold are chosen
once for the entire sequence, including rules with infinitely many bands. -/
theorem several_orders (h0 : 0 ∉ K) (pair : Consecutive K) (many : Several K) :
    ∃ C N, Growth (PairExcess K) id 2 C N ∧ Growth (DiameterExcess K) id 2 C N := by
  obtain ⟨x,low,hi⟩ := pair
  obtain ⟨y,ok,out⟩ := (several_iff h0).mp many
  let C := 1352000*(x+1)^2
  have pos : 0 < C := Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos _) _)
  have row := (ExcessTable.theorem_1_1 h0).2.2.2.2.1 x y low hi ok out
  refine ⟨C,6*y+4,⟨by decide,pos,?_⟩,⟨by decide,pos,?_⟩⟩
  · intro n hn
    obtain ⟨d,hd⟩ := (excess_exists h0 n).2
    refine ⟨(excess_exists h0 n).1,?_⟩
    intro z hz
    obtain ⟨l,k,t⟩ := row n d z hn hd hz
    change (n : ℤ) ≤ 2*z ∧ z ≤ (C : ℤ)*n
    exact ⟨by omega,by rw [← Nat.cast_mul]; exact t⟩
  · intro n hn
    obtain ⟨d,hd⟩ := (excess_exists h0 n).1
    refine ⟨(excess_exists h0 n).2,?_⟩
    intro z hz
    obtain ⟨l,k,t⟩ := row n z d hn hz hd
    exact ⟨l,by rw [← Nat.cast_mul]; exact k.trans t⟩

/-- With no consecutive pair, the quadratic constants and the
threshold are independent of the entire forbidden set. -/
theorem isolated_orders (h0 : 0 ∉ K) (sep : ¬ Consecutive K) :
    Growth (PairExcess K) (fun n => n^2) 16 9 3 ∧
    Growth (DiameterExcess K) (fun n => n^2) 16 9 3 := by
  have h : ∀ i, i ∉ K → i+1 ∈ K := by
    intro i hi
    by_contra bad
    exact sep ⟨i,hi,bad⟩
  have row := (ExcessTable.theorem_1_1 h0).2.2.2.2.2 h
  refine ⟨⟨by decide,by decide,?_⟩,⟨by decide,by decide,?_⟩⟩
  · intro n hn
    obtain ⟨d,hd⟩ := (excess_exists h0 n).2
    refine ⟨(excess_exists h0 n).1,?_⟩
    intro z hz
    obtain ⟨l,k,t⟩ := row n d z hn hd hz
    exact ⟨show ((n^2 : ℕ) : ℤ) ≤ 16*z by omega,t⟩
  · intro n hn
    obtain ⟨d,hd⟩ := (excess_exists h0 n).1
    refine ⟨(excess_exists h0 n).2,?_⟩
    intro z hz
    obtain ⟨l,k,t⟩ := row n z d hn hz hd
    exact ⟨l,k.trans t⟩

/-- Theorem 1.1. A single statement gives the four orders using
maximal allowed intervals, without supplied band witnesses. -/
theorem theorem_1_1 (h0 : 0 ∉ K) :
    (K = ∅ ∧ ∀ n, PairExcess K n 0 ∧ DiameterExcess K n 0) ∨
    (∃ s, 1 ≤ s ∧ (∀ i, i ∉ K ↔ i ≤ s) ∧
      Growth (PairExcess K) id 1 12 (2*(s+3)) ∧ ∀ n, DiameterExcess K n 0) ∨
    (Consecutive K ∧ Several K ∧ ∃ C N,
      Growth (PairExcess K) id 2 C N ∧ Growth (DiameterExcess K) id 2 C N) ∨
    (¬ Consecutive K ∧ Growth (PairExcess K) (fun n => n^2) 16 9 3 ∧
      Growth (DiameterExcess K) (fun n => n^2) 16 9 3) := by
  rcases cases_of_rule h0 with rfl | ⟨s,hs,h⟩ | ⟨p,q⟩ | h
  · exact .inl ⟨rfl,empty_excess⟩
  · exact .inr (.inl ⟨s,hs,h,initial_orders h0 hs h⟩)
  · exact .inr (.inr (.inl ⟨p,q,several_orders h0 p q⟩))
  · exact .inr (.inr (.inr ⟨h,isolated_orders h0 h⟩))

/-- The final order assertion of Theorem 3.2, with an absolute
lower constant after clearing the floor in the balanced-content estimate. -/
theorem largest_diameter (h0 : 0 ∉ K) (hn : 2 ≤ n) :
    ∃ d, IsGreatest {k | ∃ a b c, a+b+c = n ∧ Diameter K a b c k} d ∧
      n^2 ≤ 6*d ∧ d ≤ 9*n^2 := by
  obtain ⟨d,h,lo,hi⟩ := maximum_diameter h0 n
  have bound : 2^2 ≤ n^2 := Nat.pow_le_pow_left hn 2
  exact ⟨d,h,by omega,hi⟩

end PaperII
