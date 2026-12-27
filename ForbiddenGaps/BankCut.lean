import ForbiddenGaps.BankMetric

/-!
# Ambient costs of moving right particles across a cut in Lemma 4.6, Paper II
-/
namespace Bank
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
open Partitioning
variable {d e g C : ℕ}

/-- Transferring d right particles across one boundary splits the
ambient distance exactly, including zero transfer. -/
theorem split (left : erase R x = erase R y) (right : erase R u = erase R v)
    (d : ℕ) (hl : x.count R = y.count R + d) (hr : d + u.count R = v.count R) :
    distance Swap (x ++ u) (y ++ v) =
    distance Swap x (y ++ copies R d) + distance Swap (copies R d ++ u) v := by
  have l : x.Perm (y ++ copies R d) :=
    perm (by rw [project,blank,List.append_nil,left]) (by simp [copies,hl])
  have r : (copies R d ++ u).Perm v :=
    perm (by rw [project,blank,List.nil_append,right]) (by simpa [copies] using hr)
  have f : (x ++ u).Perm (y ++ v) :=
    perm (by rw [project,project,left,right]) (by simp only [List.count_append]; omega)
  rw [← isometry f,← isometry l,← isometry r]
  simp only [factors,run]
  exact Vacancy.split (by rw [projection,projection,left]) (by rw [projection,projection,right])
    d (by rw [population,population,hl]) (by rw [population,population,hr])

/-- If the incoming pile covers the demand of the next cell, its
excess d contributes exactly d times the passive length. -/
theorem large_sum (h : erase R x = erase R y) (d : ℕ) :
    distance Swap (copies R (d+y.count R) ++ x) (y ++ copies R (d+x.count R)) =
      distance Swap x (erase R x ++ copies R (x.count R)) +
      distance Swap (copies R (y.count R) ++ erase R x) y + (erase R x).length*d := by
  have m : (erase R x).count R = 0 := List.count_eq_zero.mpr (by simp [erase])
  have p : (copies R (d+y.count R) ++ x).Perm (y ++ copies R (d+x.count R)) :=
    perm (by simp [project,blank,h]) (by simp [copies]; omega)
  have l : x.Perm (erase R x ++ copies R (x.count R)) :=
    perm (by rw [project,blank,List.append_nil]; simp [erase]) (by simp [copies,m])
  have r : (copies R (y.count R) ++ erase R x).Perm y :=
    perm (by rw [project,blank,List.nil_append,show erase R (erase R x) = erase R x by
      simp [erase],h]) (by simp [copies,m])
  have e := Vacancy.large_sum (u := turn x) (v := turn y)
    (by rw [projection,projection,h]) (population y) (population x) d
  rw [← isometry p,← isometry l,← isometry r]
  have z : (turn (erase R x)).length = (erase R x).length := by simp [turn]
  rw [projection,z] at e
  simpa only [factors,run] using e

end Bank
