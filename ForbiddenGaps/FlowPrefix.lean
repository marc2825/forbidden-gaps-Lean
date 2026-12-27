import ForbiddenGaps.StockThreshold

/-!
# Vacancy coordinates at a cut, Paper II, Lemma 4.6
-/
namespace Vacancy
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Park Counting Gaps Slides
variable {x y z : Word} {M i₁ i₂ : ℕ}

/-- Number of vacancies before particle i, numbered from zero. -/
def ht (u : Word) (i : ℕ) := pre u (i+1)

/-- Locate a particle by its index in the skeleton. -/
theorem locate (hi : i < (skeleton u).length) :
    ∃ a x b, x ≠ o ∧ u = a ++ x :: b ∧ (skeleton a).length = i := by
  induction u generalizing i with
  | nil => simp at hi
  | cons x u ih =>
    by_cases e : x = o
    · subst x
      obtain ⟨a,y,b,h,rfl,l⟩ := ih hi
      exact ⟨o :: a,y,b,h,rfl,l⟩
    have f : skeleton (x :: u) = x :: skeleton u := by cases x <;> simp_all
    rw [f,List.length_cons] at hi
    cases i with
    | zero => exact ⟨[],x,u,e,rfl,rfl⟩
    | succ i =>
      obtain ⟨a,y,b,h,rfl,l⟩ := ih (Nat.lt_of_succ_lt_succ hi)
      exact ⟨x :: a,y,b,h,rfl,by cases x <;> simp_all⟩

/-- The vacancy coordinate at a displayed particle reads its prefix. -/
theorem read {s : Letter} (h : s ≠ o) (a b : Word) :
    ht (a ++ s :: b) (skeleton a).length = a.count o := by
  unfold ht
  rw [← pre_length a]
  unfold pre
  apply Finset.sum_congr rfl
  intro i hi
  have lt : i < (gaps a).length := by rw [length_gaps]; exact Finset.mem_range.mp hi
  rw [gz,gz,gaps_append_particle _ _ s h,List.getElem?_append_left lt]

/-- Heights inside the prefix are unaffected by a suffix. -/
theorem early (hi : i < (skeleton a).length) (b : Word) :
    ht (a ++ b) i = ht a i := by
  obtain ⟨u,x,v,h,rfl,rfl⟩ := locate hi
  rw [List.append_assoc,List.cons_append,read h,read h]

/-- Prefixing a word adds its vacancy count to every later height. -/
theorem late (a : Word) (hi : i < (skeleton b).length) :
    ht (a ++ b) ((skeleton a).length+i) = a.count o + ht b i := by
  obtain ⟨u,x,v,h,rfl,rfl⟩ := locate hi
  rw [← List.append_assoc,← List.length_append,← skeleton_append,read h,read h,List.count_append]

/-- Every observed height is at most the total vacancy count. -/
theorem ht_le (hi : i < (skeleton u).length) : ht u i ≤ u.count o := by
  obtain ⟨a,x,b,h,rfl,rfl⟩ := locate hi
  rw [read h,List.count_append]
  omega

/-- An initial pile shifts each particle by its full size. -/
theorem pile (t : ℕ) (hi : i < (skeleton b).length) :
    ht (copies o t ++ b) i = t + ht b i := by
  have e : skeleton (copies o t) = [] := by simpa using skeleton_replicate_append t []
  simpa [e,show (copies o t).count o = t by simp [copies]] using late (copies o t) hi

/-- A trailing pile has empty skeleton. -/
@[simp] theorem blanks (t : ℕ) : skeleton (copies o t) = [] := by
  simpa [copies] using skeleton_replicate_append t []

/-- The fixed-skeleton distance formula, indexed by particle coordinates. -/
theorem distance_sum (sk : skeleton u = skeleton v) (ho : u.count o = v.count o) :
    distance Swap u v = ∑ i ∈ Finset.range (skeleton u).length, gap (ht u i) (ht v i) := by
  rw [profile_exact sk ho]
  unfold PrefixDistance.discrepancy
  generalize (skeleton u).length = n
  induction n with
  | zero => simp [Loads.cost]
  | succ n ih =>
    rw [Loads.cost,Finset.sum_range_succ,ih]
    rfl

end Vacancy
