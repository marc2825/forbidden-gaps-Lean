import ForbiddenGaps.CopyHeight

/-!
# No backtracking at the marked coordinate

Use slide isometry only on the segment that has already been traversed.
An unused suffix witnesses that this segment is a prefix of a geodesic.
-/
namespace Copies
open Words Words.Letter Compartments Gaps Metrics Passage Symmetry
variable {K : Set ℕ} {u v w a b t : Word} {n i j k p f ρ : ℕ}

open PrefixDistance Zero
variable {x y z : Mark} {l r : ℕ}

/-- An arbitrary slide segment spends at least the total discrepancy
plus the excess variation of the distinguished coordinate. -/
theorem variation (t : Trail K x y n l r f) (hf : f = 0) :
    r = 0 ∧ Steps (SlideEdge K) x.word y.word n ∧ x.rank = y.rank ∧
      discrepancy x.word y.word + l ≤ n + delta x y := by
  induction t with
  | nil x g =>
    have h := lower (Walk.nil x.word) (skeleton x.word).length
    exact ⟨rfl,.nil _,rfl,by unfold discrepancy; omega⟩
  | @slide x y z n l r f i g e s t ih =>
    obtain ⟨a,b,c,h⟩ := ih hf
    obtain ⟨d,q⟩ := e.effect s
    have ht := marked_triangle d c (skeleton_slide s)
    have he : discrepancy x.word y.word ≤ 1 :=
      lower (Walk.cons e.swap (.nil _)) _
    exact ⟨a,.cons ⟨g,t.start,s⟩ b,d.trans c,by omega⟩
  | flip => omega

/-- The segment ends at a stopping time, possibly before the last slide
of a shortest path in this slide class. A zero-length suffix is allowed. -/
def ShortPrefix (K : Set ℕ) (u v : Word) (n : ℕ) :=
  ∃ w k, Steps (SlideEdge K) v w k ∧ ∀ m, Steps (SlideEdge K) u w m → n+k ≤ m

/-- Every prefix of a shortest slide path is shortest between its endpoints. -/
theorem ShortPrefix.minimal (s : ShortPrefix K u v n) (e : Steps (SlideEdge K) u v i) :
    n ≤ i := by
  obtain ⟨w,k,t,h⟩ := s
  exact Nat.le_of_add_le_add_right (h _ (e.join t))

/-- On a shortest segment, even truncated, the number of slides involving L
is at most the absolute change in its preceding-vacancy count. -/
theorem no_backtrack (t : Trail K x y n l r 0) (s : ShortPrefix K x.word y.word n) :
    r = 0 ∧ l ≤ delta x y := by
  obtain ⟨a,b,_,h⟩ := variation t rfl
  have d := s.minimal (SlideClasses.isometry t.start b.reach).1
  exact ⟨a,by omega⟩

/-- Only the two endpoint heights of this segment need to be bounded. -/
theorem p_slides (t : Trail K x y n l r 0) (s : ShortPrefix K x.word y.word n)
    (a : x.height ≤ p) (b : y.height ≤ p) : l ≤ p := by
  apply (no_backtrack t s).2.trans
  unfold delta
  omega

/-- Every slide segment can carry an arbitrary initial mark. In particular
the zero-flip requirement in a stopped path follows from the slide edges. -/
theorem follow_slides (x : Mark) (g : Admissible K x.word)
    (h : Steps (SlideEdge K) x.word v n) :
    ∃ y l, y.word = v ∧ Trail K x y n l 0 0 := by
  generalize hx : x.word = u at h
  induction h generalizing x with
  | nil => exact ⟨x,0,hx,.nil x g⟩
  | cons e _ ih =>
    subst_vars
    obtain ⟨y,i,a,b⟩ := track x (swap_iff.mpr (.inl e.2.2))
    obtain ⟨z,l,hz,t⟩ := ih y (b.symm ▸ e.2.1) b
    exact ⟨z,_,hz,.slide g a (by rw [b]; exact e.2.2) t⟩

/-- An entire shortest segment qualifies by taking an empty suffix. -/
theorem ShortPrefix.full (h : ∀ m, Steps (SlideEdge K) u v m → n ≤ m) :
    ShortPrefix K u v n := ⟨v,0,.nil _,h⟩

/-- Even without optimality, each unit of net height change needs a
slide of the designated occurrence. -/
theorem height_lower (t : Trail K x y n l r f) (hf : f = 0) :
    delta x y ≤ l := by
  induction t with
  | nil => simp [delta]
  | slide _ e s _ ih =>
    have a := (e.effect s).2
    have b := ih hf
    unfold delta at *
    omega
  | flip => omega

/-- The number of slides of the marked L on any shortest prefix equals
its absolute change of height, including the case of zero net change. -/
theorem height_exact (t : Trail K x y n l 0 0) (s : ShortPrefix K x.word y.word n) :
    l = delta x y := Nat.le_antisymm (no_backtrack t s).2 (height_lower t rfl)

/-- At every intermediate cut of a shortest slide segment, the height
lies between the endpoint heights. This rules out any reversal. -/
theorem between (u : Trail K x y n l 0 0) (v : Trail K y z i j 0 0)
    (s : ShortPrefix K x.word z.word (n+i)) :
    (x.height ≤ y.height ∧ y.height ≤ z.height) ∨
      (z.height ≤ y.height ∧ y.height ≤ x.height) := by
  have a := height_lower u rfl
  have b := height_lower v rfl
  have h := height_exact (u.join v) s
  unfold delta at *
  omega

end Copies
