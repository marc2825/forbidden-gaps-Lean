import ForbiddenGaps.ExponentialBounds

/-!
# The finite forbidden-set criterion in Paper I, Corollary 1.3(c)

A nonzero nonsingleton band has a distinct forbidden predecessor. This
bounds the number of walls by the cardinality of the forbidden set.
-/
namespace ContentGrowth
open Counting Words Words.Letter Finset
variable {K : Set ℕ} {a b c n m h j t l : ℕ}

/-- A positive isolated gap has the two forbidden neighbors in the paper.
It cannot be 1 when zero is allowed. -/
theorem isolated_iff (h0 : 0 ∉ K) :
    Iso K l ↔ 2 ≤ l ∧ l ∉ K ∧ l-1 ∈ K ∧ l+1 ∈ K := by
  constructor
  · rintro ⟨p,u,v,w⟩
    have pred : l-1 ∈ K := v.resolve_left (by omega)
    have nz : l-1 ≠ 0 := fun e => h0 (e ▸ pred)
    exact ⟨by omega,u,pred,w⟩
  · rintro ⟨p,u,v,w⟩
    exact ⟨by omega,u,.inr v,w⟩

/-- Sending each counted minimum to its predecessor embeds it into K. -/
theorem beta_finite (fin : K.Finite) (b : ℕ) : beta K b ≤ fin.toFinset.card := by
  obtain ⟨s,mem,card⟩ := starts_size K b
  rw [← card]
  apply card_le_card_of_injOn (fun i => i-1)
  · intro i hi
    exact fin.mem_toFinset.mpr ((mem i).mp hi).1.2.1
  · intro i hi k hk eq
    have p := ((mem i).mp hi).1.1
    have q := ((mem k).mp hk).1.1
    change i-1 = k-1 at eq
    omega

/-- In the finite case with no positive isolated value, one plus the
number of forbidden gaps bounds all content counts. -/
theorem finite_upper (h0 : 0 ∉ K) (fin : K.Finite) (none : NoIso K) (a b c : ℕ) :
    number K a b c ≤ 1 + fin.toFinset.card := by
  by_cases e : a*c = 0
  · rw [number, if_pos e]; omega
  · have d := mt Nat.mul_eq_zero.mpr e
    rw [(number_correct h0 a b c).unique
      (count_no_iso h0 none (by omega) (by omega) b)]
    exact Nat.add_le_add_left (beta_finite fin b) 1

/-- Paper I, Corollary 1.3(c), boundedness is equivalent to the absence
of positive isolated gaps for any finite forbidden set omitting zero. -/
theorem finite_iff (h0 : 0 ∉ K) (fin : K.Finite) :
    BoundedCounts K ↔ NoIso K := by
  constructor
  · exact fun bounded _ iso => unbounded h0 iso bounded
  · exact fun none => ⟨_, fun a b c =>
      ⟨_,number_correct h0 a b c,finite_upper h0 fin none a b c⟩⟩

/-- The equivalent test in terms of triples of consecutive integers. -/
theorem neighbor_test (h0 : 0 ∉ K) (fin : K.Finite) :
    BoundedCounts K ↔ ¬ ∃ l, 2 ≤ l ∧ l ∉ K ∧ l-1 ∈ K ∧ l+1 ∈ K := by
  rw [finite_iff h0 fin]
  simp only [NoIso, isolated_iff h0, not_exists]

/-- Paper I, Corollary 1.3(c), both alternatives with explicit bounds. -/
theorem corollary_1_3c (h0 : 0 ∉ K) (fin : K.Finite) :
    (BoundedCounts K ↔ NoIso K) ∧
    (∀ l, 2 ≤ l → l ∉ K → l-1 ∈ K → l+1 ∈ K →
      ∀ n, 2 ^ ((n+1)/(l+4)) ≤ peak K n ∧ peak K n ≤ 3 ^ n) := by
  refine ⟨finite_iff h0 fin, ?_⟩
  intro l e u v w n
  have h := exponential h0 ((isolated_iff h0).mpr ⟨e,u,v,w⟩) n
  exact ⟨h.1,h.2.1.trans h.2.2⟩

end ContentGrowth
