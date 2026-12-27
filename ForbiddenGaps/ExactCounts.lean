import ForbiddenGaps.CleanFactor
import ForbiddenGaps.PackedReduction

/-!
# Counting actual flips and slides, Paper II, Appendix C
-/
namespace Sweep
open Words Words.Letter Compartments Gaps Metrics Passage
variable {K J : Set ℕ} {u v w : Word} {i j k t : ℕ}

/-- Exact edge counts, with no rule for increasing a budget. -/
inductive Counted (K : Set ℕ) : Word → Word → ℕ → ℕ → Prop where
  | nil (u) : Counted K u u 0 0
  | slide {u v} : Zero.SlideEdge K u v → Counted K u v 1 0
  | flip {u v} : edges K u v → Words.Flip u v → Counted K u v 0 1
  | join {u v w i j k t} : Counted K u v i j → Counted K v w k t → Counted K u w (i+k) (j+t)

/-- Each counted path gives a legal walk of exactly the total length. -/
theorem Counted.steps (s : Counted K u v i j) : Steps (edges K) u v (i+j) := by
  induction s with
  | nil => exact .nil _
  | slide e => exact .cons ⟨e.1,e.2.1,swap_iff.mpr (.inl e.2.2)⟩ (.nil _)
  | flip e _ => exact .cons e (.nil _)
  | join _ _ x y => rw [Nat.add_add_add_comm]; exact x.join y

/-- A flip is one adjacent exchange on the skeleton. -/
theorem flip_projects (p : Words.Flip u v) : Swap (skeleton u) (skeleton v) := by
  rcases p with ⟨a,b,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · simp only [skeleton_append,skeleton]
    exact Swap.mk _ _ L R (by decide)
  · simp only [skeleton_append,skeleton]
    exact Swap.mk _ _ R L (by decide)

/-- Discard the slides. Exactly one skeleton step survives per flip. -/
theorem Counted.project (s : Counted K u v i j) :
    Steps Swap (skeleton u) (skeleton v) j := by
  induction s with
  | nil => exact .nil _
  | slide e => rw [Zero.skeleton_slide e.2.2]; exact .nil _
  | flip _ h => exact .cons (flip_projects h) (.nil _)
  | join _ _ x y => exact x.join y

/-- The actual number of flips is at least the skeleton distance. -/
theorem Counted.lower (s : Counted K u v i j) : binary o u v ≤ j := by
  rw [binary,erase_o,erase_o]
  exact (exact_of_steps s.project).2 j s.project

/-- A route with upper budgets admits a refinement to actual counts. -/
theorem Route.realize (p : Route K u v i j) :
    ∃ x y, x ≤ i ∧ y ≤ j ∧ Counted K u v x y := by
  induction p with
  | nil => exact ⟨_,_,le_rfl,le_rfl,.nil _⟩
  | slide e => exact ⟨_,_,le_rfl,le_rfl,.slide e⟩
  | flip e f => exact ⟨_,_,le_rfl,le_rfl,.flip e f⟩
  | join _ _ a b =>
    obtain ⟨_,_,h,k,q⟩ := a
    obtain ⟨_,_,g,l,r⟩ := b
    exact ⟨_,_,Nat.add_le_add h g,Nat.add_le_add k l,.join q r⟩
  | weaken _ l r a =>
    obtain ⟨_,_,h,k,q⟩ := a
    exact ⟨_,_,h.trans l,k.trans r,q⟩

/-- If the flip budget equals the skeleton distance it is attained exactly. -/
theorem Route.tight (p : Route K u v i (binary o u v)) :
    ∃ x ≤ i, Counted K u v x (binary o u v) := by
  obtain ⟨x,y,h,g,q⟩ := p.realize
  exact ⟨x,h,(Nat.le_antisymm g q.lower) ▸ q⟩

/-- Relaxing admissibility along a budgeted path preserves both budgets. -/
theorem Route.relax (p : Route J u v i j) (f : ∀ {w}, Admissible J w → Admissible K w) :
    Route K u v i j := by
  induction p with
  | nil => exact .nil _
  | slide e => exact .slide ⟨f e.1,f e.2.1,e.2.2⟩
  | flip e h => exact .flip ⟨f e.1,f e.2.1,e.2.2⟩ h
  | join _ _ x y => exact x.join y
  | weaken _ l r x => exact x.weaken l r

end Sweep
