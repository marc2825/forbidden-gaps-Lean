import ForbiddenGaps.CellSelect
import ForbiddenGaps.CleanCuts

/-!
# A common passive order and packed bonds for Lemma 4.5, Paper II
-/
namespace Partitioning
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
variable {X Y : Letter} {d f g : Word}

/-- A word beginning literally with L, with no initial vacancies. -/
def Begins (w : Word) := ∃ t, w = L :: t

/-- Cells end with RR before cleaning for vacancy motion and end
with L followed by p vacancies for right-particle motion. -/
def cap (Y : Letter) (p : ℕ) : Word :=
  if Y = R then [R,R] else L :: copies o p

/-- The literal ending after cleaning. -/
def endWord (Y : Letter) (p : ℕ) : Word :=
  if Y = R then [R] else L :: copies o p

/-- A common order L^k Y^m before the cap. The k or m bound pays
for the selected letters outside the untouched middle. -/
theorem layout (r : Mode X Y) (f : Supply X Y (k+1) m u b)
    (lim : k+1+b.length ≤ n ∨ 1+m+b.length ≤ n) :
    ∃ w, Begins w ∧ erase X w = copies L (k+1) ++ copies Y m ∧
      Ambient u (w ++ b) (2*n*u.length) := by
  have el : erase X (copies L (k+1)) = copies L (k+1) := by
    rcases r with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [erase,copies]
  rcases lim with d|d
  · obtain ⟨w,e,g⟩ := take_L r f d
    exact ⟨_,⟨copies L k ++ w,by simp [copies,List.replicate_succ]⟩,
      by rw [project,el,e],g⟩
  obtain ⟨w,e,g⟩ := take_Y r f d
  have ey : erase X (copies Y m) = copies Y m := by
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [erase,copies]
  have one : erase X [L] = [L] := by rcases r with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
  rw [← List.append_assoc] at g
  refine ⟨([L] ++ w) ++ copies Y m,⟨w ++ copies Y m,rfl⟩,?_,g⟩
  rw [project,project,ey,one,e]
  simp [copies,List.replicate_succ]

/-- Cleaning starts with the same physical L and preserves an
entire trailing guard. For a double R only the last R is needed. -/
theorem clean_ends (r : Mode X Y) (f : Begins w) (p : ℕ) :
    Begins (Batch.clean (w ++ cap Y p)) ∧
    ∃ z, Batch.clean (w ++ cap Y p) = z ++ endWord Y p := by
  constructor
  · obtain ⟨z,rfl⟩ := f
    exact ⟨_,rfl⟩
  rcases r with ⟨_,rfl⟩|⟨_,rfl⟩
  · refine ⟨Batch.clean (w ++ [R]),?_⟩
    change Batch.clean (w ++ [R,R]) = _ ++ [R]
    rw [show w ++ [R,R] = (w ++ [R]) ++ [R] by simp,
      Batch.clean_joint (by simp [last])]
    rfl
  exact ⟨Batch.clean w,by simpa [cap,endWord] using Batch.clean_end w p⟩

/-- Right cleaning preserves both possible passive projections. -/
theorem clean_projection (r : Mode X Y) (u : Word) :
    erase X (Batch.clean u) = erase X u := by
  rcases r with ⟨rfl,_⟩|⟨rfl,_⟩
  · rw [erase_o,erase_o]
    exact (Batch.right u).sk.symm
  exact (Batch.right u).fixed.symm

end Partitioning
