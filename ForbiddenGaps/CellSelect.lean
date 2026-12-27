import ForbiddenGaps.CellCuts
import ForbiddenGaps.StockChange

/-!
# Selecting a bounded prefix and suffix for Lemma 4.5, Paper II
-/
namespace Partitioning
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
variable {X Y : Letter} {d f g : Word}

/-- Extract two short lists in one pass, then move the second one
to the end. Unselected letters keep their relative order. -/
theorem place (fit : Seed.Fits (a ++ b) u) (lim : (a ++ b).length ≤ n) :
    ∃ t, Ambient u ((a ++ t) ++ b) (2*n*u.length) := by
  obtain ⟨t,m⟩ := Seed.extract fit
  have l := m.1.length_eq
  rw [List.length_append] at l
  have d := (exchange b t).before a
  rw [List.append_assoc] at m
  refine ⟨t,?_⟩
  rw [List.append_assoc]
  apply (m.join d).weaken
  rw [Nat.two_mul,Nat.add_mul]
  have z : b.length ≤ n := by simp only [List.length_append] at lim; omega
  rw [Nat.mul_comm t.length]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ lim) (Nat.mul_le_mul z (by omega))

/-- A projection containing only one passive species is determined
by its count, even if the moving letters are interleaved arbitrarily. -/
theorem single_species (r : Mode X Y) (u : Word) :
    (L ∉ u → erase X u = copies Y (u.count Y)) ∧
    (Y ∉ u → erase X u = copies L (u.count L)) := by
  induction u with
  | nil => simp [erase,copies]
  | cons a u ih =>
    unfold erase copies at *
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases a <;>
      simp [List.replicate_succ] at * <;> grind

/-- Passive counts are exact and the required suffix cannot use
more moving letters than the window supplies. -/
def Supply (X Y : Letter) (k m : ℕ) (u b : Word) :=
  u.count L = k + b.count L ∧ u.count Y = m + b.count Y ∧ b.count X ≤ u.count X

/-- When k is small, select all k left particles before the middle
and leave just Y's among its passive letters. -/
theorem take_L (r : Mode X Y) (f : Supply X Y k m u b)
    (lim : k + b.length ≤ n) :
    ∃ w, erase X w = copies Y m ∧
      Ambient u ((copies L k ++ w) ++ b) (2*n*u.length) := by
  obtain ⟨hl,hy,hx⟩ := f
  have fit : Seed.Fits (copies L k ++ b) u := by
    intro a
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases a <;>
      simp [copies,List.count_replicate] <;> omega
  obtain ⟨t,h⟩ := place fit (by simpa [copies] using lim : (copies L k ++ b).length ≤ n)
  have d := h.1.count_eq L
  have e := h.1.count_eq Y
  have ne : Y ≠ L := by rcases r with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  simp [copies,List.count_replicate,Ne.symm ne] at d e
  exact ⟨t,by rw [(single_species r t).1 (List.count_eq_zero.mp (by omega)),
    show t.count Y = m by omega],h⟩

/-- When m is small, select all m copies of Y and only the first
L. All remaining passive letters in the middle are L's. -/
theorem take_Y (r : Mode X Y) (f : Supply X Y (k+1) m u b)
    (lim : 1+m+b.length ≤ n) :
    ∃ w, erase X w = copies L k ∧
      Ambient u (([L] ++ w) ++ (copies Y m ++ b)) (2*n*u.length) := by
  obtain ⟨hl,hy,hx⟩ := f
  have fit : Seed.Fits ([L] ++ (copies Y m ++ b)) u := by
    intro a
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases a <;>
      simp [copies,List.count_replicate] <;> omega
  obtain ⟨t,h⟩ := place (n := n) fit (by simp [copies]; omega)
  have d := h.1.count_eq L
  have e := h.1.count_eq Y
  have ne : Y ≠ L := by rcases r with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  simp [copies,List.count_replicate,ne,Ne.symm ne] at d e
  exact ⟨t,by rw [(single_species r t).2 (List.count_eq_zero.mp (by omega)),
    show t.count L = k by omega],h⟩

end Partitioning
