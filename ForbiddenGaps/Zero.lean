import ForbiddenGaps.Flip

/-!
# The gap `0` is forbidden: Paper I, Proposition 6.1 (core)

Paper I, Proposition 6.1 (`0 ∈ K`): "Any flip either requires neighboring letters `LR`
(which cannot occur) or produces them. Thus all edges of `G_K(a,b,c)` are slides."
Two words are in the same component iff they have the same skeleton, the same band at
every bond, and the same sum of gaps over every compartment.

This module proves the first part completely: with `0 ∈ K` no admissible flip exists
(`not_flip`), every edge of `G_K` is a slide (`edge_slide`), reachability in `G_K` is
reachability by admissible slides (`reach_iff_slideReach`), and the skeleton is invariant
along every path (`reach_skeleton`). The invariance of bands and compartment sums
(the "only if" direction of Proposition 6.1) is in `ForbiddenGaps.Slides`; the converse
and the isometry are proved in ForbiddenGaps.SlideClasses.
-/

namespace Zero

open Words Words.Letter Gaps

variable {K : Set ℕ} {u v w w' : Word}

/-- Edges of `G_K` that are slides. -/
def SlideEdge (K : Set ℕ) (w w' : Word) : Prop :=
  Admissible K w ∧ Admissible K w' ∧ Slide w w'

/-- Reachability by admissible slides only (paths of `SlideEdge K`). -/
def SlideReach (K : Set ℕ) : Word → Word → Prop := Relation.ReflTransGen (SlideEdge K)

/-- Admissible slides are reversible. -/
theorem SlideEdge.symm (h : SlideEdge K w w') : SlideEdge K w' w :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Reachability by admissible slides is symmetric. -/
theorem SlideReach.symm (h : SlideReach K w w') : SlideReach K w' w :=
  Relation.ReflTransGen.symmetric (fun _ _ e => SlideEdge.symm e) h

/-- A word reached by admissible slides from an admissible word is admissible. -/
theorem SlideReach.admissible (h : SlideReach K w w') (hw : Admissible K w) :
    Admissible K w' := by
  induction h with
  | refl => exact hw
  | tail _ e _ => exact e.2.1

/-- A slide does not change the skeleton. -/
theorem skeleton_slide (h : Slide w w') : skeleton w = skeleton w' := by
  obtain ⟨u, v, p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;>
    cases p <;> simp_all [skeleton_append]

/-- Paths of admissible slides do not change the skeleton. -/
theorem slideReach_skeleton (h : SlideReach K w w') : skeleton w = skeleton w' := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans (skeleton_slide e.2.2)

/-- With `0 ∈ K` an admissible word has no factor `LR`. -/
theorem no_LR (h0 : 0 ∈ K) (hw : Admissible K w) : ¬ [L, R] <:+: w := hw 0 h0

/-- **No admissible flip** when `0 ∈ K`: a flip needs `LR` before or after it. -/
theorem not_flip (h0 : 0 ∈ K) (hw : Admissible K w) (hw' : Admissible K w') : ¬ Flip w w' := by
  rintro ⟨u, v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ((Flip.admissible_LR u v).mp hw).2.1 h0
  · exact ((Flip.admissible_LR u v).mp hw').2.1 h0

/-- With `0 ∈ K` every edge of `G_K` is a slide. -/
theorem edge_slide (h0 : 0 ∈ K) (h : Edge (Admissible K) w w') : Slide w w' := by
  rcases swap_iff.mp h.2.2 with hs | hf
  · exact hs
  · exact absurd hf (not_flip h0 h.1 h.2.1)

/-- With `0 ∈ K`, reachability in `G_K` coincides with reachability by admissible slides. -/
theorem reach_iff_slideReach (h0 : 0 ∈ K) :
    Reach (Admissible K) w w' ↔ SlideReach K w w' := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ e ih => exact ih.tail ⟨e.1, e.2.1, edge_slide h0 e⟩
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ e ih => exact ih.tail ⟨e.1, e.2.1, swap_iff.mpr (Or.inl e.2.2)⟩

/-- **Paper I, Proposition 6.1 (skeleton invariance).** With `0 ∈ K`, all words in one
component of `G_K` have the same skeleton. -/
theorem reach_skeleton (h0 : 0 ∈ K) (h : Reach (Admissible K) w w') :
    skeleton w = skeleton w' :=
  slideReach_skeleton ((reach_iff_slideReach h0).mp h)

end Zero
