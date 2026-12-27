import ForbiddenGaps.Slides
import ForbiddenGaps.Symmetry
import Mathlib.Tactic.FinCases

/-!
# Finite sanity checks against the figures of Paper I

These are **finite computations**, not general theorems. They check that the encodings
used in this project (skeleton list indices, gap vector indices, bonds, tightness, `inv`,
admissibility) agree with the worked examples printed in Paper I. All proofs are by
`rfl`, `decide` or `simp` (kernel reduction); `native_decide` is not used.

* Figure 2: `K = {2, 4}`, `w = o L ooo R o L o R R oo L o`, content `(3, 9, 3)`, skeleton
  `L R L R R L`, gap vector `(1, 3, 1, 1, 0, 2, 1)`, bonds `1` (tight, band `{3}`) and
  `3` (loose, band `{0, 1}`).
* Figure 3: `K = {1, 3}`, the five words of Case 2b of Lemma 3.4 with `inv = 3, 4, 4, 3, 2`;
  the first move is a flip `LR → RL` that Lemma 2.4(b) declares admissible.
-/

namespace Examples

open Words Words.Letter Gaps Slides

/-- The word of Figure 2. -/
def fig2 : Word := [o, L, o, o, o, R, o, L, o, R, R, o, o, L, o]

/-- Figure 2: the word has content `(3, 9, 3)` (finite check). -/
theorem fig2_content : content fig2 = (3, 9, 3) := by decide

/-- Figure 2: the skeleton is `L R L R R L` (finite check). -/
theorem fig2_skeleton : skeleton fig2 = [L, R, L, R, R, L] := rfl

/-- Figure 2: the gap vector is `(1, 3, 1, 1, 0, 2, 1)` (finite check). -/
theorem fig2_gaps : gaps fig2 = [1, 3, 1, 1, 0, 2, 1] := rfl

/-- Figure 2: the word is `{2, 4}`-admissible (finite check). -/
theorem fig2_admissible : Admissible {2, 4} fig2 := by
  simp [fig2, admissible_cons]

/-- Bond `1` of Figure 2 is tight (its gap `3` is an isolated allowed value). -/
theorem fig2_tight : IsTight {2, 4} fig2 1 := by
  refine ⟨⟨0, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩ <;> simp [gz, gaps, fig2, bump]

/-- Bond `3` of Figure 2 is loose (gap `1`, band `{0, 1}`). -/
theorem fig2_loose : IsBond fig2 3 ∧ ¬ IsTight {2, 4} fig2 3 := by
  refine ⟨⟨2, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨-, -, h, -⟩
  simp [gz, gaps, fig2, bump] at h

/-- The five words of Figure 3 (`K = {1, 3}`). -/
def fig3 : Fin 5 → Word
  | 0 => [L, o, o, R, o, L, R, o, L, o, o, R]
  | 1 => [L, o, o, R, o, R, L, o, L, o, o, R]
  | 2 => [L, o, o, R, R, L, o, o, L, o, o, R]
  | 3 => [L, o, o, R, L, R, o, o, L, o, o, R]
  | 4 => [L, o, o, L, R, R, o, o, L, o, o, R]

/-- The values of `inv` printed in Figure 3. -/
theorem fig3_inv : (List.ofFn fun i => inv (fig3 i)) = [3, 4, 4, 3, 2] := rfl

/-- All five words of Figure 3 are `{1, 3}`-admissible. -/
theorem fig3_admissible (i : Fin 5) : Admissible {1, 3} (fig3 i) := by
  fin_cases i <;> simp [fig3, admissible_cons]

/-- The first move of Figure 3 is the flip `LR → RL` at `τ`, admissible by Lemma 2.4(b):
the particle before it is `R` and the particle after it is `L`. -/
theorem fig3_first_flip :
    fig3 0 = [L, o, o, R, o] ++ L :: R :: [o, L, o, o, R] ∧
      fig3 1 = [L, o, o, R, o] ++ R :: L :: [o, L, o, o, R] ∧
      Admissible {1, 3} (fig3 1) := by
  refine ⟨rfl, rfl, ?_⟩
  have h0 : Admissible {1, 3} ([L, o, o, R, o] ++ L :: R :: [o, L, o, o, R]) :=
    fig3_admissible 0
  have := (Flip.flip_LR_RL_iff h0).mpr ⟨by simp [last], by simp⟩
  exact this

end Examples
