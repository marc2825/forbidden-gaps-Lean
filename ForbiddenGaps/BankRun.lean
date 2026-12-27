import ForbiddenGaps.BankProtection

/-!
# Turning the moving bank around the terminal guard in Lemma 4.6, Paper II
-/
namespace Bank
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
open Partitioning
variable {d e g C : ℕ}
variable {b₁ b₂ : Word} {N : ℕ}

/-- A free left cut allows an arbitrary right-particle run to be
appended without affecting the next boundary. -/
theorem add_R (h : Pile.Left K a) (i : ℕ) : Pile.Left K (a ++ copies R i) := by
  have g := free_right h.1 admissible_nil h.2 (copies R i) (by simp [copies])
  refine ⟨by simpa using g,?_⟩
  cases i with
  | zero => simpa [copies] using h.2
  | succ i =>
    rw [show copies R (i+1) = copies R i ++ [R] from List.replicate_succ']
    simp [last]

/-- Appending one L-run and the guarded gap is legal before a
suffix starting in a particle. -/
theorem guard_run (rules : Rules K p) (f : Pile.Left K a)
    (g : Admissible K b) (s : Starts b) (m : ℕ) :
    Admissible K (a ++ copies L (m+1) ++ copies o p ++ b) := by
  have h := guard_good rules.middle (f.add rules.zero (u := copies L m)
    (by simp [copies])) s g
  rw [show copies L (m+1) = copies L m ++ [L] from List.replicate_succ']
  simpa only [List.append_assoc,List.singleton_append] using h

/-- A vacancy rectangle crosses right particles at exact cost,
provided the boundary on the left is free. -/
theorem rectangle (f : Pile.Left K a) (g : Admissible K b) (k t : ℕ) :
    Budget K (a ++ (copies R k ++ (copies o t ++ b)))
      (a ++ (copies o t ++ (copies R k ++ b))) (k*t) := by
  have r := Sweep.run (p := R) (y := L) (by decide) (by decide) (by decide)
    (free_right f.1 g f.2) k t
  simpa only [List.append_assoc,Nat.add_zero] using cost r.symm

/-- One right particle stays behind while the p vacancies cross
the remaining k+1. Reverse the last contact to expose the guard. -/
theorem turn_back (rules : Rules K p) (f : Pile.Left K a)
    (g : Admissible K b) (m k : ℕ) :
    Budget K (a ++ (copies L (m+1) ++ (copies R (k+2) ++ (copies o p ++ b))))
      (a ++ (copies L m ++ R :: L :: (copies o p ++ (copies R (k+1) ++ b))))
      ((k+1)*p+1) := by
  have l := f.seal rules.zero (u := copies L (m+1)) (by simp [copies])
  have t := rectangle l g (k+1) p
  have h := f.seal rules.zero (u := copies L m) (by simp [copies])
  have y : Starts (copies R (k+1) ++ b) :=
    ⟨R,copies R k ++ b,by decide,by simp [copies,List.replicate_succ]⟩
  have z : Admissible K (copies R (k+1) ++ b) := by
    have e : Pile.Left K [] := ⟨admissible_nil,by decide⟩
    exact free_right e.1 g e.2 _ (by simp)
  have w := guard_good rules.middle h.1 y z
  have e : Admissible K ((a ++ copies L m) ++ R :: L :: (copies o p ++ (copies R (k+1) ++ b))) :=
    by simpa only [List.append_assoc,List.singleton_append,List.cons_append] using w
  have d := (edge (Flip.edge_RL_LR rules.zero e)).symm
  rw [show copies R (k+2) = R :: copies R (k+1) from List.replicate_succ]
  simp only [show copies L (m+1) = copies L m ++ [L] from List.replicate_succ',
    List.append_assoc,List.cons_append,List.nil_append] at d t ⊢
  exact t.join d

end Bank
