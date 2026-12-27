import ForbiddenGaps.Contact

/-!
# A closed slide class with no possible flip

A terminal word with at least one LR bond and no bond in the band of
zero is obstructed. This intermediate criterion will be separated into
walls and jams. All descents are bracketed by singleton slots and therefore
keep their positive gaps along every slide path.
-/
namespace Classification
open Words Words.Letter Gaps Slides Zero Reduction Packing

variable {K : Set ℕ} {a b u v w : Word} {i : ℕ}

/-- A low bond has a gap in the band of zero. -/
def Low (K : Set ℕ) (w : Word) (i : ℕ) := IsBond w i ∧ SameBand K (gz w i) 0

/-- The local obstruction, prior to splitting into walls and jams. -/
def Blocked (K : Set ℕ) (w : Word) :=
  Final K w ∧ (∃ i, IsBond w i) ∧ ∀ i, ¬ Low K w i

/-- An adjacent LR in the word yields an LR bond of gap zero. -/
theorem contact_gap (a b : Word) :
    ∃ i, IsBond (a ++ L :: R :: b) i ∧ gz (a ++ L :: R :: b) i = 0 := by
  refine ⟨(skeleton a).length + 1,⟨(skeleton a).length,rfl,?_,?_⟩,?_⟩
  · simp [skeleton_append]
  · simp [skeleton_append]
  · rw [gz,Flip.gaps_flip _ _ _ _ (by decide) (by decide),
      ← length_gaps,List.getElem?_append_right le_rfl]
    simp

/-- An adjacent RL in the word gives a descent of gap zero. -/
theorem descent_gap (a b : Word) :
    ∃ i, Down (a ++ R :: L :: b) i ∧ gz (a ++ R :: L :: b) i = 0 := by
  refine ⟨(skeleton a).length + 1,⟨(skeleton a).length,rfl,?_,?_⟩,?_⟩
  · simp [skeleton_append]
  · simp [skeleton_append]
  · rw [gz,Flip.gaps_flip _ _ _ _ (by decide) (by decide),
      ← length_gaps,List.getElem?_append_right le_rfl]
    simp

/-- The band relation is symmetric. -/
theorem same_rev {a b : ℕ} (h : SameBand K a b) : SameBand K b a := by
  intro k lo hi
  exact h k (by omega) (by omega)

/-- A terminal descent is separated from both neighboring slots by
singleton bonds. -/
theorem sides (f : Final K w) (d : Down w i) :
    IsTight K w (i-1) ∧ IsTight K w (i+1) :=
  Terminal.bracket (fun _ t => bond_iff.mpr t.1) (final_iff.mp f) (down_iff.mpr d)

/-- The load of a slot between consecutive singleton bonds is fixed on
the entire slide class. -/
theorem descent_fixed (hu : Admissible K u) (f : Final K u)
    (p : SlideReach K u v) (d : Down u i) : gz u i = gz v i := by
  obtain ⟨l,r⟩ := sides f d
  have pos := (down_iff.mpr d).1
  have e := (sum_Ico_slideReach hu p).2.2 i i
    (.inr ⟨i-1,by omega,l⟩) (.inr r)
  simpa using e

/-- Starting at a terminal word, any slide path ends at another terminal word. -/
theorem final_slide (hu : Admissible K u) (f : Final K u) (p : SlideReach K u v) :
    Final K v := by
  have s := slideReach_skeleton p
  have te : IsTight K u = IsTight K v :=
    funext fun j => propext (tight_iff_slideReach hu p j)
  intro i d
  have d' := d.congr s.symm
  refine ⟨(descent_fixed hu f p d') ▸ (f i d').1,?_⟩
  intro j le free same
  rw [← te] at same
  exact (f i d').2 j (by rw [s]; exact le) (fun b => free (isBond_of_skeleton s b)) same

/-- Obstruction depends only on the three slide invariants. -/
theorem blocked_slide (hu : Admissible K u) (h : Blocked K u) (p : SlideReach K u v) :
    Blocked K v := by
  obtain ⟨f,⟨i,bi⟩,high⟩ := h
  obtain ⟨s,band,_⟩ := slideReach_invariants hu p
  refine ⟨final_slide hu f p,⟨i,isBond_of_skeleton s bi⟩,?_⟩
  rintro j ⟨bv,lo⟩
  have bu := isBond_of_skeleton s.symm bv
  exact high j ⟨bu,(band j bu).trans lo⟩

/-- Neither orientation of an adjacent unlike particle pair can occur
in a blocked word. -/
theorem no_flip (hu : Admissible K u) (h : Blocked K u) : ¬ Words.Flip u v := by
  rintro ⟨a,b,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · obtain ⟨i,bi,eq⟩ := contact_gap a b
    exact h.2.2 i ⟨bi,by rw [← eq]; exact SameBand.refl (gz_not_mem hu bi)⟩
  · obtain ⟨i,d,z⟩ := descent_gap a b
    have := (h.1 i d).1
    omega

/-- Arbitrary admissible paths starting in a blocked class consist solely
of slides. In particular each such class is an entire component. -/
theorem closed (hu : Admissible K u) (h : Blocked K u) (p : Reach (Admissible K) u v) :
    SlideReach K u v := by
  induction p with
  | refl => exact .refl
  | tail _ e ih =>
    refine ih.tail ⟨e.1,e.2.1,?_⟩
    exact (swap_iff.mp e.2.2).resolve_right (no_flip e.1 (blocked_slide hu h ih))

/-- Each obstructed component is an isometric copy of its vertex set
in the ambient graph, as used in Paper II. -/
theorem blocked_isometry (hu : Admissible K u) (h : Blocked K u)
    (p : Reach (Admissible K) u v) :
    SlideClasses.Optimal K u v (PrefixDistance.discrepancy u v) :=
  SlideClasses.isometry hu (closed hu h p)

end Classification
