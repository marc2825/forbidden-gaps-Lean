import ForbiddenGaps.CopyMark

/-!
# Legal passage through a block of copies

Both original endpoints suffice. This includes a right particle crossing
the block and a vacancy temporarily trapped between two left particles.
-/
namespace Copies
open Words Words.Letter Compartments Gaps Metrics Passage Symmetry
variable {K : Set ℕ} {u v w a b t : Word} {n i j k p f ρ : ℕ}

variable {x y : Mark} {s : Letter}

/-- No forbidden factor can straddle a cut immediately before L. -/
theorem split_L : Admissible K (a ++ L :: t) ↔
    Admissible K a ∧ Admissible K (L :: t) := by
  simp [admissible_append,first]

/-- Duplicating a left particle once preserves admissibility for every K. -/
theorem double_L (h : Admissible K (a ++ L :: t)) :
    Admissible K (a ++ L :: L :: t) := by
  obtain ⟨ha,ht⟩ := split_L.mp h
  exact split_L.mpr ⟨ha,(admissible_cons _ _).mpr ⟨by simp [first],ht⟩⟩

/-- Repeating the marked occurrence any number of times preserves legality. -/
theorem Mark.good (h : Admissible K x.word) (ρ : ℕ) : Admissible K (x.expand ρ) := by
  induction ρ with
  | zero => exact h
  | succ n ih =>
    cases n with
    | zero => exact double_L (a := x.left) h
    | succ k =>
      simp only [expand,List.replicate_succ,List.cons_append] at *
      exact double_L ih

/-- The middle configuration takes its left and right boundary data from
opposite endpoints of the swap. No new restriction on K is needed. -/
theorem middle (g : Admissible K (a ++ s :: L :: t))
    (h : Admissible K (a ++ L :: s :: t)) :
    Admissible K (a ++ L :: s :: L :: t) := by
  obtain ⟨ha,ht⟩ := split_L.mp h
  refine split_L.mpr ⟨ha,(admissible_cons _ _).mpr ⟨?_,((admissible_append _ _).mp g).2.1⟩⟩
  intro _ hs
  cases s with
  | L | o => simp [first] at hs
  | R => exact ((admissible_cons _ _).mp ht).1 rfl rfl

/-- Pass a different letter through every copy, one legal edge at a time. -/
theorem across (d : s ≠ L) (g : Admissible K (a ++ s :: L :: t))
    (h : Admissible K (a ++ L :: s :: t)) (ρ : ℕ) :
    Steps (Edge (Admissible K)) (Mark.expand ⟨a ++ [s],t⟩ ρ)
      (Mark.expand ⟨a,s :: t⟩ ρ) (ρ+1) := by
  induction ρ generalizing a with
  | zero =>
    simp only [Mark.expand,List.replicate_zero,List.nil_append,List.append_assoc,
      List.cons_append]
    exact .cons ⟨g,h,Swap.mk a t s L d⟩ (.nil _)
  | succ n ih =>
    have ga : Admissible K (Mark.word ⟨a ++ [s],t⟩) := by simpa [Mark.word]
    have gm : Admissible K (Mark.word ⟨a ++ [L,s],t⟩) := by
      simpa [Mark.word] using middle g h
    have go := ih (a := a ++ [L]) (by simpa using middle g h) (by simpa using double_L h)
    have start := Mark.good ga (n+1)
    have mid := Mark.good gm n
    simp only [Mark.expand,List.replicate_succ,List.append_assoc,List.cons_append,
      List.nil_append] at go start mid ⊢
    exact .cons ⟨start,mid,Swap.mk a _ s L d⟩ go

/-- Untouched transpositions cost one, touched transpositions cost ρ+1. -/
theorem Move.expand (e : Move x y i) (g : Admissible K x.word) (h : Admissible K y.word)
    (ρ : ℕ) : Steps (Edge (Admissible K)) (x.expand ρ) (y.expand ρ) (1 + ρ*i) := by
  induction e with
  | before t e =>
    rw [Nat.mul_zero,Nat.add_zero]
    exact .cons ⟨Mark.good g ρ,Mark.good h ρ,Park.swap_suffix e _⟩ (.nil _)
  | after t e =>
    rw [Nat.mul_zero,Nat.add_zero]
    exact .cons ⟨Mark.good g ρ,Mark.good h ρ,Collar.prepend_swap t
      (Collar.prepend_swap _ (Collar.prepend_swap [L] e))⟩ (.nil _)
  | cross a t s d =>
    rw [Nat.mul_one,Nat.add_comm]
    exact across d (by simpa [Mark.word] using g) h ρ
  | rev _ ih => exact (ih h g).reverse (fun _ _ e => e.symm)

end Copies
