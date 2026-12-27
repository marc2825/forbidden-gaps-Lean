import ForbiddenGaps.PileCharge
import ForbiddenGaps.SweepSlides
import ForbiddenGaps.SweepFlips

/-!
# Crossing an ascending block, Paper II, Lemma A.6
-/
namespace Pile
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Sweep

/-- An admissible left exterior giving a free cut. -/
def Left (K : Set ℕ) (a : Word) := Admissible K a ∧ last a ≠ some L

/-- An admissible right exterior giving a free cut. -/
def Right (K : Set ℕ) (b : Word) := Admissible K b ∧ first b ≠ some R

/-- Adjoining a packed segment at a free left cut. -/
theorem Left.add (h : Left K a) (h0 : 0 ∉ K) (c : o ∉ u) :
    Admissible K (a ++ u) :=
  (admissible_append _ _).mpr ⟨h.1,
    (admissible_of_o_not_mem c).mpr (fun e => (h0 e).elim),fun x => (h.2 x).elim⟩

/-- Adjoining a packed segment at a free right cut. -/
theorem Right.add (h : Right K b) (h0 : 0 ∉ K) (c : o ∉ u) :
    Admissible K (u ++ b) :=
  (admissible_append _ _).mpr ⟨(admissible_of_o_not_mem c).mpr (fun e => (h0 e).elim),
    h.1,fun _ x => (h.2 x).elim⟩

/-- A packed segment is legal between free cuts. -/
theorem good (h0 : 0 ∉ K) (x : Left K a) (y : Right K b) (c : o ∉ u) :
    Admissible K (a ++ u ++ b) :=
  (admissible_append _ _).mpr ⟨x.add h0 c,y.1,fun _ z => (y.2 z).elim⟩

/-- The final R secures the next left cut. -/
theorem Left.seal (h : Left K a) (h0 : 0 ∉ K) (c : o ∉ u) :
    Left K (a ++ u ++ [R]) := by
  refine ⟨?_,by simp [last]⟩
  rw [List.append_assoc]
  exact h.add h0 (by simp [c])

/-- The initial L secures the next right cut. -/
theorem Right.seal (h : Right K b) (h0 : 0 ∉ K) (c : o ∉ u) :
    Right K (L :: (u ++ b)) := by
  refine ⟨?_,by simp⟩
  exact h.add (u := L :: u) h0 (by simp [c])

/-- Trailing vacancies preserve a free left cut. -/
theorem Left.pad (h : Left K a) (n : ℕ) : Left K (a ++ copies o n) := by
  refine ⟨(admissible_append _ _).mpr ⟨h.1,admissible_of_L_not_mem (by simp [copies]),
    fun x => (h.2 x).elim⟩,?_⟩
  rw [last_pad]; exact h.2

/-- Leading vacancies preserve a free right cut. -/
theorem Right.pad (h : Right K b) (n : ℕ) : Right K (copies o n ++ b) := by
  refine ⟨(admissible_append _ _).mpr ⟨admissible_of_L_not_mem (by simp [copies]),
    h.1,fun _ x => (h.2 x).elim⟩,?_⟩
  rw [first_pad]; exact h.2

/-- Translate a mixed ascending block L^(i+1) R^(j+1) past the pile.
The two descending pieces have sizes j+1 and i+1. Their surrounding
flips cost at most 2(i+j+2)-2. -/
theorem mixed (h0 : 0 ∉ K) (x : Left K a) (y : Right K b) (i j n : ℕ) :
    Route K (a ++ copies L (i+1) ++ copies R (j+1) ++ copies o n ++ b)
      (a ++ copies o n ++ copies L (i+1) ++ copies R (j+1) ++ b)
      (((i+1)+(j+1))*n) (2*(i+j+1)) := by
  have el : copies L (i+1) = copies L i ++ [L] := List.replicate_succ'
  have er : copies R (j+1) = R :: copies R j := List.replicate_succ
  have left := x.seal h0 (u := copies L i) (by simp [copies])
  have right := y.seal h0 (u := copies R j) (by simp [copies])
  have one := (order h0 1 (j+1) (a := a ++ copies L i) (b := copies o n ++ b)
    (by simpa [List.append_assoc] using
      good h0 x (y.pad n) (u := copies L i ++ copies R (j+1) ++ copies L 1) (by simp [copies]))).symm
  have two := (travel left.1 y.1 left.2 y.2 1 j n).symm
  have three := order h0 1 j (a := a ++ copies L i ++ [R] ++ copies o n) (b := b)
    (by simpa [List.append_assoc] using
      good h0 (left.pad n) y (u := copies R j ++ copies L 1) (by simp [copies]))
  have four := (order h0 i 1 (a := a) (b := copies o n ++ L :: (copies R j ++ b))
    (by simpa [List.append_assoc] using
      good h0 x (right.pad n) (u := copies R 1 ++ copies L i) (by simp [copies]))).symm
  have five := (travel x.1 right.1 x.2 right.2 i 1 n).symm
  have six := order h0 (i+1) 1 (a := a ++ copies o n) (b := copies R j ++ b)
    (by simpa [List.append_assoc] using
      good h0 (x.pad n) y (u := copies R 1 ++ copies L (i+1) ++ copies R j) (by simp [copies]))
  simp only [block,el,er,show copies L 1 = [L] from rfl,show copies R 1 = [R] from rfl,
    List.append_assoc,List.cons_append,List.nil_append] at one two three four five six ⊢
  apply (((((one.join two).join three).join four).join five).join six).weaken
  · rw [Nat.add_mul (i+1) (j+1),Nat.add_comm 1 j]
    omega
  · simp only [Nat.mul_one,Nat.one_mul]
    omega

end Pile
