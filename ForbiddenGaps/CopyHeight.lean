import ForbiddenGaps.CopyTrail

/-!
# The tracked particle as a coordinate of slide distance

The one-dimensional triangle inequality can be separated from the sum.
A shortest slide path cannot spend more on any coordinate than its net change.
-/
namespace Copies
open Words Words.Letter Compartments Gaps Metrics Passage Symmetry
variable {K : Set ℕ} {u v w a b t : Word} {n i j k p f ρ : ℕ}

open PrefixDistance Slides
variable {x y z : Mark} {l r : ℕ}

/-- The tracked coordinate occurs in the distance formula. -/
theorem Mark.valid (x : Mark) : 0 < x.rank ∧ x.rank ≤ (skeleton x.word).length := by
  simp [rank,word,skeleton_append]

/-- The gap profile at the tracked rank counts the vacancies on its left. -/
theorem Mark.read (x : Mark) : profile x.word x.rank = x.height := by
  unfold profile height word rank
  rw [← pre_length x.left]
  unfold pre
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have e : i < (gaps x.left).length := by rw [length_gaps]; exact Finset.mem_range.mp hi
  rw [gz,gz,gaps_append_particle _ _ L (by decide),List.getElem?_append_left e]

/-- Absolute change of the tracked height. -/
def delta (x y : Mark) := ((x.height : ℤ) - y.height).natAbs

/-- During a slide, rank is fixed and height changes by one exactly when
the tracked occurrence takes part. -/
theorem Move.effect (e : Move x y i) (h : Slide x.word y.word) :
    x.rank = y.rank ∧ delta x y = i := by
  induction e with
  | before t e =>
    simp only [Mark.rank,length_skeleton,delta,Mark.height,e.count_eq]
    simp
  | after => simp [delta,Mark.height,Mark.rank]
  | cross a t s d =>
    cases s with
    | L => exact (d rfl).elim
    | o =>
      simp [Mark.rank,skeleton_append,delta,Mark.height]
    | R =>
      have f : Words.Flip (Mark.word ⟨a ++ [R],t⟩) (Mark.word ⟨a,R :: t⟩) :=
        ⟨a,t,.inr ⟨by simp [Mark.word],rfl⟩⟩
      have p := Flip.inv_slide h
      have q := Flip.inv_flip f
      omega
  | rev _ ih =>
    obtain ⟨h₁,h₂⟩ := ih h.symm
    refine ⟨h₁.symm,?_⟩
    unfold delta at *
    omega

/-- Triangle inequality for the cost on any initial set of coordinates. -/
theorem triangle (a b c : Loads.Profile) (n : ℕ) :
    Loads.cost a c n ≤ Loads.cost a b n + Loads.cost b c n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => simp only [Loads.cost]; omega

/-- Keep the slack in the triangle inequality at any specified coordinate. -/
theorem separate (a b c : Loads.Profile) (hi : 0 < i) (hn : i ≤ n) :
    Loads.cost a c n + (a i - b i).natAbs + (b i - c i).natAbs ≤
      Loads.cost a b n + Loads.cost b c n + (a i - c i).natAbs := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [Loads.cost]
    by_cases e : i = n+1
    · subst i
      have h := triangle a b c n
      omega
    · have h := ih (by omega)
      omega

/-- Distinguish the tracked coordinate when composing slide paths. -/
theorem marked_triangle (h : x.rank = y.rank) (k : y.rank = z.rank)
    (s : skeleton x.word = skeleton y.word) :
    discrepancy x.word z.word + delta x y + delta y z ≤
      discrepancy x.word y.word + discrepancy y.word z.word + delta x z := by
  have u := separate (profile x.word) (profile y.word) (profile z.word) x.valid.1 x.valid.2
  rw [x.read,h,y.read,k,z.read] at u
  unfold discrepancy delta
  rw [← s]
  exact u

end Copies
