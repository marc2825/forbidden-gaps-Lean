import ForbiddenGaps.FiniteDichotomy

/-!
# The positive multiples of three in Paper I, Corollary 1.3(d)

The exact count uses natural subtraction so that b=0 is also covered.
The same calculation gives the exact maximum for every total length.
-/
namespace ContentGrowth
open Counting Words Words.Letter Finset
variable {K : Set ℕ} {a b c n m h j t l : ℕ}

/-- The infinite forbidden set {3,6,9,...}. -/
def thirds : Set ℕ := {i | 0 < i ∧ i % 3 = 0}

/-- Zero is allowed in the periodic example. -/
theorem zero_allowed : 0 ∉ thirds := by
  simp [thirds]

/-- Arbitrarily large positive multiples of three are forbidden. -/
theorem thirds_infinite : thirds.Infinite := by
  intro fin
  have bound : ∀ i ∈ thirds, i ≤ fin.toFinset.sup id := by
    intro i hi
    exact le_sup (f := id) (fin.mem_toFinset.mpr hi)
  let m := fin.toFinset.sup id
  have u : 3*(m+1) ≤ m := bound _ (by change 0 < 3*(m+1) ∧ 3*(m+1) % 3 = 0; omega)
  omega

/-- Each positive allowed value has an allowed neighbor. -/
theorem thirds_no_iso : NoIso thirds := by
  intro i hi
  obtain ⟨_,_,p,q⟩ := (isolated_iff zero_allowed).mp hi
  change 0 < i-1 ∧ (i-1) % 3 = 0 at p
  change 0 < i+1 ∧ (i+1) % 3 = 0 at q
  omega

/-- The positive nonsingleton bands start exactly at 4,7,10,... . -/
theorem thirds_start (i : ℕ) : Start thirds i ↔ 4 ≤ i ∧ i % 3 = 1 := by
  simp only [Start, thirds, Set.mem_setOf_eq]
  omega

/-- The zero-based parameter j indexes the band with minimum 3j+4. -/
theorem thirds_starts_size (b : ℕ) :
    Sized (fun i => Start thirds i ∧ i ≤ b) ((b-1)/3) := by
  have r : Sized (fun j => j < (b-1)/3) ((b-1)/3) :=
    ⟨range _, fun _ => mem_range, card_range _⟩
  apply r.via (fun j => 3*j+4)
  · intro j hj
    rw [thirds_start]
    omega
  · intro i j _ _ e
    omega
  · intro i hi
    rw [thirds_start] at hi
    exact ⟨(i-4)/3,by omega,by omega⟩

/-- The exact number of contributing bands for every vacancy budget. -/
theorem thirds_beta (b : ℕ) : beta thirds b = (b-1)/3 :=
  (starts_size thirds b).unique (thirds_starts_size b)

/-- For positive particle populations the exact count is 1+floor((b-1)/3)
with truncated subtraction, including at zero vacancies. -/
theorem thirds_number (ha : 1 ≤ a) (hc : 1 ≤ c) (b : ℕ) :
    number thirds a b c = 1 + (b-1)/3 := by
  rw [(number_correct zero_allowed a b c).unique
    (count_no_iso zero_allowed thirds_no_iso ha hc b), thirds_beta]

/-- This sharper linear bound covers all three populations, including zeros. -/
theorem thirds_upper (a b c : ℕ) : number thirds a b c ≤ 1 + (b-1)/3 := by
  by_cases e : a*c = 0
  · rw [number, if_pos e]; omega
  · have d := mt Nat.mul_eq_zero.mpr e
    exact (thirds_number (by omega) (by omega) b).le

/-- At length n the maximum is max(1, floor(n/3)). -/
theorem thirds_peak (n : ℕ) : peak thirds n = max 1 (n/3) := by
  apply le_antisymm
  · obtain ⟨a,b,c,len,e⟩ := attained thirds n
    rw [← e]
    by_cases z : a*c = 0
    · rw [number, if_pos z]; omega
    · have d := mt Nat.mul_eq_zero.mpr z
      have := thirds_upper a b c
      omega
  · by_cases hn : n < 2
    · have := (at_least_one thirds 0 n 0).trans (le_peak thirds (n := n) (by omega))
      omega
    · have u := le_peak thirds (show 1+(n-2)+1 = n by omega)
      rw [thirds_number le_rfl le_rfl] at u
      omega

/-- Counts are unbounded along the contents (1,3m+1,1). -/
theorem thirds_unbounded : ¬ BoundedCounts thirds := by
  rintro ⟨m,upper⟩
  obtain ⟨N,s,t⟩ := upper 1 (3*m+1) 1
  have e := s.unique (number_correct zero_allowed 1 (3*m+1) 1)
  rw [thirds_number le_rfl le_rfl] at e
  omega

/-- Paper I, Corollary 1.3(d), unbounded counts and the stated linear bound
for actual component sets of the periodic example. -/
theorem corollary_1_3d : thirds.Infinite ∧ ¬ BoundedCounts thirds ∧
    ∀ a b c, ∃ N, Sized (IsComponent thirds a b c) N ∧ N ≤ 1+(b+1)/3 := by
  refine ⟨thirds_infinite,thirds_unbounded,fun a b c => ⟨_,number_correct zero_allowed a b c,?_⟩⟩
  have := thirds_upper a b c
  omega

end ContentGrowth
