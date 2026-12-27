import ForbiddenGaps.SeedPrevious

/-!
# Moving an R across one or two L's, Paper II, Lemma A.3
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

namespace Seed
variable {x y z : Word}

/-- A factor with one or two L's can start with all of them,
followed by the R of a contact. -/
theorem take_pair (r : Rules K p) (g : Admissible K u) (h : Contact u)
    (n : u.count L = k+1) (small : k ≤ 1) :
    ∃ v, Pay K p u (copies L k ++ L :: R :: v) 1 := by
  have pos : 1 ≤ u.count R := by obtain ⟨a,b,rfl⟩ := h; simp; omega
  have fit : Fits (copies L k ++ [L,R]) u := by
    intro x
    cases x <;> simp [copies,List.count_replicate,n,pos]
  obtain ⟨v,d⟩ := front fit (by simp [copies]; omega)
  have no : L ∉ v := spent d.1 (by simp [copies,n])
  have gt := (Flip.admissible_LR (copies L k) v).mpr
    ⟨left_good (by simp [copies]),r.zero,admissible_of_L_not_mem no⟩
  simp only [List.append_assoc,List.cons_append,List.nil_append] at d
  exact ⟨v,pay (local_move r (contact_main r.zero g h)
    (contact_main r.zero gt ⟨_,_,rfl⟩) (.inl (by omega)) d)⟩

/-- Moving the preceding R across the selected L's takes one or
two always-legal RL flips. The new contact has an adjacent second R. -/
theorem pass_pair (r : Rules K p) (small : k ≤ 1)
    (g : Admissible K (a ++ R :: (copies L k ++ L :: R :: v))) :
    Pay K p (a ++ R :: (copies L k ++ L :: R :: v))
      ((a ++ copies L k) ++ L :: R :: R :: v) 1 := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · simp [copies] at g ⊢
    exact short p (up r g) (by decide) (by simp)
  · have e := up (a := a) (b := L :: R :: v) r g
    have d := up (a := a ++ [L]) (b := R :: v) r (by simpa using e.good g)
    simp only [List.append_assoc,List.cons_append,List.nil_append] at d
    simpa [copies] using short p (e.join d) le_rfl (by simp)

end Seed

end Park
