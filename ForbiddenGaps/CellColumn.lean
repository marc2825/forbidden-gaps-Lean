import ForbiddenGaps.EndSplit

/-!
# The first sufficient group of columns in Lemma 4.5, Paper II
-/
namespace Partitioning
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
variable {Y : Letter}

/-- Every nontrivial cut is made immediately before a physical L. -/
def Start (t : Word) := t = [] ∨ ∃ z, t = L :: z

/-- A cut followed by an additional column is still legal. -/
theorem Start.append (c : Start t) (b : Word) : Start (t ++ L :: b) := by
  rcases c with rfl|⟨z,rfl⟩
  · exact .inr ⟨b,rfl⟩
  exact .inr ⟨_,rfl⟩

/-- A group has enough passive letters to form a cell without a loan. -/
def Enough (Y : Letter) (p : ℕ) (s : Word) := 2 ≤ s.count L ∧ p ≤ s.count Y

/-- Split a sufficient word into the prefix before the decisive
column, the column, and the tail. Removing the last column repeatedly
avoids an assumption on the initial run before the first L. -/
theorem first_group (e : Enough Y p s) :
    ∃ a b t, s = (a ++ b) ++ t ∧ Start t ∧ Start b ∧ b.count L = 1 ∧
      ¬ Enough Y p a ∧ Enough Y p (a ++ b) := by
  induction n : s.length using Nat.strong_induction_on generalizing s with
  | h n ih =>
    have m : L ∈ s := List.count_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) e.1)
    obtain ⟨a,b,rfl,no⟩ := last_occ m
    by_cases d : Enough Y p a
    · obtain ⟨a',b',t,u,f,fb,l,h,g⟩ := ih a.length (by simp at n; omega) d rfl
      exact ⟨a',b',t ++ L :: b,by rw [u,List.append_assoc (a' ++ b')],
        f.append b,fb,l,h,g⟩
    exact ⟨a,L :: b,[],by simp,.inl rfl,.inr ⟨b,rfl⟩,
      by simp [List.count_eq_zero.mpr no],d,e⟩

/-- The only split requiring a loan has a left part with at least
three L's and fewer than p copies of Y. -/
theorem split_counts (last : b.count L = 1) (d : ¬ Enough Y p a)
    (lh : 3 < (a ++ b).count L) (rh : 2*p ≤ (a ++ b).count Y) :
    3 ≤ a.count L ∧ a.count Y < p ∧ 2*p ≤ a.count Y + b.count Y := by
  rw [List.count_append] at lh rh
  unfold Enough at d
  omega

end Partitioning
