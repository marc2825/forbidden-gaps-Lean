import ForbiddenGaps.HighDistance

/-!
# Paths with separate slide and flip budgets for Paper II 3.2

The two numbers are upper bounds. Each nonempty building block is
an actual legal edge. Composition adds the two budgets separately.
-/
namespace Sweep
open Words Words.Letter Symmetry Compartments Packing
variable {K : Set ℕ} {a b u v w : Word} {i j k q t : ℕ}

/-- Reachability with at most i slides and j flips. -/
inductive Route (K : Set ℕ) : Word → Word → ℕ → ℕ → Prop where
  | nil (u) : Route K u u 0 0
  | slide {u v} : Zero.SlideEdge K u v → Route K u v 1 0
  | flip {u v} : Edge (Admissible K) u v → Words.Flip u v → Route K u v 0 1
  | join {u v w i j k t} : Route K u v i j → Route K v w k t → Route K u w (i+k) (j+t)
  | weaken {u v i j k t} : Route K u v i j → i ≤ k → j ≤ t → Route K u v k t

/-- Forget the split between moves and retain an actual bounded path. -/
theorem Route.path (p : Route K u v i j) :
    ∃ n ≤ i+j, Steps (Edge (Admissible K)) u v n := by
  induction p with
  | nil => exact ⟨0,le_rfl,.nil _⟩
  | slide e =>
    exact ⟨1,le_rfl,.cons ⟨e.1,e.2.1,swap_iff.mpr (.inl e.2.2)⟩ (.nil _)⟩
  | flip e _ => exact ⟨1,le_rfl,.cons e (.nil _)⟩
  | join _ _ x y =>
    obtain ⟨i,hi,p⟩ := x
    obtain ⟨j,hj,q⟩ := y
    exact ⟨_,by show i+j ≤ _; omega,p.join q⟩
  | weaken _ _ _ x =>
    obtain ⟨i,hi,p⟩ := x
    exact ⟨i,by omega,p⟩

/-- The certification preserves the multiplicity of every letter. -/
theorem Route.perm (p : Route K u v i j) : u.Perm v := by
  obtain ⟨_,_,s⟩ := p.path
  exact (show Path K u v from s.reach).perm

/-- Legality propagates from the initial vertex. -/
theorem Route.good (p : Route K u v i j) (h : Admissible K u) : Admissible K v := by
  obtain ⟨_,_,s⟩ := p.path
  exact (show Path K u v from s.reach).prop h

/-- Reversal preserves both budgets. -/
theorem Route.symm (p : Route K u v i j) : Route K v u i j := by
  induction p with
  | nil => exact .nil _
  | slide e => exact .slide e.symm
  | flip e f => exact .flip e.symm f.symm
  | join _ _ x y => exact (y.join x).weaken (by omega) (by omega)
  | weaken _ l r x => exact x.weaken l r

/-- Reflection preserves both budgets. -/
theorem Route.mirror (p : Route K u v i j) : Route K (sigma u) (sigma v) i j := by
  induction p with
  | nil => exact .nil _
  | slide e =>
    exact .slide ⟨admissible_sigma.mpr e.1,admissible_sigma.mpr e.2.1,slide_sigma e.2.2⟩
  | flip e f => exact .flip (edge_sigma.mpr e) (flip_sigma f)
  | join _ _ x y => exact x.join y
  | weaken _ l r x => exact x.weaken l r

/-- An existing slide path uses no flips. -/
theorem from_slides (p : Steps (Zero.SlideEdge K) u v i) : Route K u v i 0 := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact ((Route.slide e).join ih).weaken (by omega) le_rfl

end Sweep
