import ForbiddenGaps.CopyPass

/-!
# Exact path lifting, Paper II, Lemma A.1

The four counters track all swaps, slides touching L, flips touching L,
and all flips, respectively. No shortest-path hypothesis enters this part.
-/
namespace Copies
open Words Words.Letter Compartments Gaps Metrics Passage Symmetry
variable {K : Set ℕ} {u v w a b t : Word} {n i j k p f ρ : ℕ}

variable {x y z : Mark} {l r : ℕ}

/-- A legal path with its marked occurrence carried through every edge. -/
inductive Trail (K : Set ℕ) : Mark → Mark → ℕ → ℕ → ℕ → ℕ → Prop
  | nil (x : Mark) (g : Admissible K x.word) : Trail K x x 0 0 0 0
  | slide {x y z : Mark} {n l r f i : ℕ} (g : Admissible K x.word)
      (e : Move x y i) (s : Slide x.word y.word) (t : Trail K y z n l r f) :
      Trail K x z (n+1) (l+i) r f
  | flip {x y z : Mark} {n l r f i : ℕ} (g : Admissible K x.word)
      (e : Move x y i) (s : Words.Flip x.word y.word) (t : Trail K y z n l r f) :
      Trail K x z (n+1) l (r+i) (f+1)

/-- Every legal path starting at a specified L admits such a tracking. -/
theorem follow (x : Mark) (g : Admissible K x.word) (h : Steps (Edge (Admissible K)) x.word v n) :
    ∃ y l r f, y.word = v ∧ Trail K x y n l r f := by
  generalize hx : x.word = u at h
  induction h generalizing x with
  | nil => exact ⟨x,0,0,0,hx,.nil x g⟩
  | cons e _ ih =>
    subst_vars
    obtain ⟨y,i,a,b⟩ := track x e.2.2
    obtain ⟨z,l,r,f,hz,t⟩ := ih y (b.symm ▸ e.2.1) b
    rcases swap_iff.mp a.swap with s | s
    · exact ⟨z,_,_,_,hz,.slide g a s t⟩
    · exact ⟨z,_,_,_,hz,.flip g a s t⟩

/-- The initial word of a marked path is admissible even at length zero. -/
theorem Trail.start (t : Trail K x y n l r f) : Admissible K x.word := by
  cases t <;> assumption

/-- Erasing marks recovers the original length and legality. -/
theorem Trail.steps (t : Trail K x y n l r f) : Steps (Edge (Admissible K)) x.word y.word n := by
  induction t with
  | nil => exact .nil _
  | slide g e _ t ih | flip g e _ t ih => exact .cons ⟨g,t.start,e.swap⟩ ih

/-- Concatenation adds all four counters separately. -/
theorem Trail.join {m a b c : ℕ} (t : Trail K x y n l r f) (w : Trail K y z m a b c) :
    Trail K x z (n+m) (l+a) (r+b) (f+c) := by
  induction t with
  | nil => simpa
  | slide g e s _ ih =>
    simpa only [Nat.add_right_comm _ _ m,Nat.add_right_comm _ _ a] using
      Trail.slide g e s (ih w)
  | flip g e s _ ih =>
    simpa only [Nat.add_right_comm _ _ m,Nat.add_right_comm _ _ b,Nat.add_right_comm _ _ c] using
      Trail.flip g e s (ih w)

/-- Lemma A.1, first assertion. Repeating L adds exactly ρ swaps for each
slide and each flip involving that occurrence. -/
theorem lemma_A_1_lift (t : Trail K x y n l r f) (ρ : ℕ) :
    Steps (Edge (Admissible K)) (x.expand ρ) (y.expand ρ) (n + ρ*(l+r)) := by
  induction t with
  | nil => simp only [Nat.add_zero,Nat.mul_zero]; exact .nil _
  | slide g e _ t ih | flip g e _ t ih =>
    have h := (e.expand g t.start ρ).join ih
    simp only [Nat.mul_add] at h ⊢
    convert h using 1
    omega

end Copies
