import ForbiddenGaps.CellColumn

/-!
# An inventory plan for both passive projections in Lemma 4.5, Paper II
-/
namespace Partitioning
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
variable {Y : Letter}

/-- The first counter is the L inventory. The second is the Y
inventory for Y = R. For Y = o, add p and subtract six to obtain
the physical inventory. The lower bound eight makes this exact. -/
def Reserve (p l r : ℕ) := 2 ≤ l ∧ l ≤ p+9 ∧ 8 ≤ r ∧ r ≤ p+8

/-- One transition conserves the two passive populations. The
bounds on its output are slightly tighter than those in Lemma 4.5. -/
structure Transfer (Y : Letter) (p l r i j h q : ℕ) (s : Word) : Prop where
  before : Reserve p l r
  after : Reserve p i j
  left : l + s.count L = h+i
  other : r + s.count Y = q+j
  large : 2 ≤ h ∧ p ≤ q
  small : h ≤ 3 ∨ q < 2*p

/-- A list of cuts with packet inventories. Every step preceding the
last donation consumes at least one L. The last raw piece may be empty. -/
inductive Plan (Y : Letter) (p : ℕ) : ℕ → ℕ → Word → Prop
  | final {l r h q : ℕ} {s : Word}
      (pay : Transfer Y p l r (p+6) 8 h q s) : Plan Y p l r s
  | step {l r i j h q : ℕ} {s t : Word}
      (pay : Transfer Y p l r i j h q s)
      (pos : 0 < s.count L) (cut : Start t) (tail : Plan Y p i j t) :
      Plan Y p l r (s ++ t)

/-- A deficient final group receives two L's and p copies of Y.
This applies also to the empty ending after a complete group. -/
theorem finish (hp : 2 ≤ p) (e : ¬ Enough Y p s) : Plan Y p (p+8) (p+8) s := by
  unfold Enough at e
  apply Plan.final (h := s.count L+2) (q := s.count Y+p)
  constructor <;> try unfold Reserve
  all_goals omega

/-- Exchange one L for precisely the missing number of Y's. The
next column restores the original packet and keeps at least p Y's. -/
theorem loan (hp : 2 ≤ p) (c : Start b) (lone : b.count L = 1)
    (left : 3 ≤ a.count L) (few : a.count Y < p)
    (sum : 2*p ≤ a.count Y+b.count Y)
    (cut : Start t) (tail : Plan Y p (p+8) (p+8) t) :
    Plan Y p (p+8) (p+8) ((a ++ b) ++ t) := by
  have f : Transfer Y p (p+8) (p+8) (p+9) (8+a.count Y) (a.count L-1) p a := by
    constructor <;> try unfold Reserve
    all_goals omega
  have g : Transfer Y p (p+9) (8+a.count Y) (p+8) (p+8) 2
      (a.count Y+b.count Y-p) b := by
    constructor <;> try unfold Reserve
    all_goals omega
  rw [List.append_assoc]
  have cb : Start (b ++ t) := by
    rcases c with rfl|⟨z,rfl⟩
    · simp at lone
    exact .inr ⟨_,rfl⟩
  exact .step f (by omega) cb (.step g (by omega) cut tail)

/-- Every projection has a finite schedule. Its cells have at most
three L's or fewer than 2p copies of Y. -/
theorem plan (hp : 2 ≤ p) (Y : Letter) (s : Word) : Plan Y p (p+8) (p+8) s := by
  induction n : s.length using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases e : Enough Y p s
    · obtain ⟨a,b,t,rfl,cut,c,lone,d,g⟩ := first_group e
      have le := List.count_le_length (a := L) (l := b)
      have tail := ih t.length (by simp only [List.length_append] at n; omega) t rfl
      by_cases small : (a ++ b).count L ≤ 3 ∨ (a ++ b).count Y < 2*p
      · have pay : Transfer Y p (p+8) (p+8) (p+8) (p+8)
            ((a ++ b).count L) ((a ++ b).count Y) (a ++ b) :=
          ⟨by unfold Reserve; omega,by unfold Reserve; omega,by omega,by omega,g,small⟩
        exact .step pay (by have := g.1; omega) cut tail
      obtain ⟨m,f,h⟩ := split_counts lone d (by omega) (by omega)
      exact loan hp c lone m f h cut tail
    exact finish hp e

end Partitioning
