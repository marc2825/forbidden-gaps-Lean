import ForbiddenGaps.EqTransfer

/-!
# Free markers and trapped classes

The obstruction is defined over the whole slide class. A legal marker
transfer always witnesses freedom at each end.
-/
namespace EqualEnds
open Bin
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

/-- Some marker can be taken out of its bin without violating the constraint. -/
def Free (A : Nat → Prop) (w : Row) := ∃ b, b.mark ∈ w ∧ ok A b
/-- A marker can be freed after a sequence of slides. -/
def Mobile (A : Nat → Prop) (w : Row) := ∃ v, Slides A w v ∧ Free A v
/-- A legal row whose slide class has no free marker. -/
def Trapped (A : Nat → Prop) (w : Row) := Good A w ∧ ¬ Mobile A w

/-- A free marker remains free in any surrounding row. -/
theorem Free.frame (h : Free A w) (l r : Row) : Free A (l ++ w ++ r) := by
  obtain ⟨b,m,g⟩ := h
  exact ⟨b,by simp [m],g⟩

/-- Trapping persists along slides. -/
theorem Trapped.along (h : Trapped A w) (s : Slides A w v) : Trapped A v := by
  refine ⟨s.ends.2,?_⟩
  rintro ⟨u,t,g⟩
  exact h.2 ⟨u,s.join t,g⟩

/-- A subrow of a trapped row is trapped with its inherited flags. -/
theorem Trapped.part (h : Trapped A (l ++ w ++ r)) : Trapped A w := by
  obtain ⟨⟨gl,gw⟩,gr⟩ := (show (Good A l ∧ Good A w) ∧ Good A r by
    simpa only [good_cat] using h.1)
  refine ⟨gw,?_⟩
  rintro ⟨v,s,fv⟩
  exact h.2 ⟨_,s.frame gl gr,fv.frame _ _⟩

/-- Trapping rules out a free marker at the current row. -/
theorem Trapped.lock (h : Trapped A w) : ¬ Free A w :=
  fun f => h.2 ⟨w,.stay h.1,f⟩

/-- Every occupied bin in a trapped row has one marker and a forbidden load. -/
theorem Trapped.single (h : Trapped A w) (m : a ∈ w) (x : 0 < a.x) :
    a.x = 1 ∧ ¬ A a.z ∧ a.side = false := by
  cases a with
  | mk s z i =>
    cases i with
    | zero => exact False.elim (Nat.lt_irrefl 0 x)
    | succ i =>
      have no : ¬ ok A ⟨s,z,i⟩ := fun g => h.lock ⟨⟨s,z,i⟩,m,g⟩
      have t : i = 0 := Nat.eq_zero_of_not_pos fun p => no (.inl (.inr p))
      exact ⟨congrArg Nat.succ t,fun p => no (.inr p),
        Bool.eq_false_iff.mpr fun p => no (.inl (.inl p))⟩

/-- Trapped rows have no marker in an outer bin. -/
theorem Trapped.outer (h : Trapped A w) (m : a ∈ w) (o : a.side = true) : a.x = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro t
  have := (h.single m t).2.2
  simp [o] at this

/-- A non-slide transfer exposes a free marker at both ends. -/
theorem Step.or_free (s : Step true u v) (g : Good A u) (t : Good A v) :
    Step false u v ∨ (Free A u ∧ Free A v) := by
  induction s with
  | water => exact .inl (.water _ _ _ _)
  | token l a b r =>
    simp only [good_cat,good_cons] at g t
    exact .inr ⟨⟨b,by simp,t.2.2.1⟩,⟨a,by simp,g.2.1⟩⟩
  | rev _ ih =>
    rcases ih t g with h | h
    · exact .inl h.rev
    · exact .inr h.symm

/-- A trapped class is already an entire component. -/
theorem Trapped.onlySlides (h : Trapped A u) (s : Route A u v) : Slides A u v := by
  induction s with
  | stay g => exact .stay g
  | edge g t s =>
    exact .edge g t ((s.or_free g t).resolve_right fun m => h.lock m.1)
  | join _ _ ih jh =>
    exact .join (ih h) (jh (h.along (ih h)))

/-- Trapped and mobile rows cannot be connected. -/
theorem Trapped.separate (h : Trapped A u) (f : Mobile A v) : ¬ Route A u v :=
  fun s => (h.along (h.onlySlides s)).2 f

/-- A marker with no vacancies is free when zero is allowed. -/
theorem freeZero (h : A 0) (m : a ∈ w) (x : 0 < a.x) (z : a.z = 0) : Free A w := by
  cases a with
  | mk s n i =>
    cases i with
    | zero => exact False.elim (Nat.lt_irrefl 0 x)
    | succ i => exact ⟨⟨s,n,i⟩,m,.inr (z ▸ h)⟩

/-- A truly inner, unmarked bin whose vacancy count is isolated. -/
def Wall (A : Nat → Prop) (c : Bin) := c.side = false ∧ c.x = 0 ∧ Iso A c.z

/-- The separating bin from the transfer obstruction is an inner gap
containing no marker. -/
theorem Trapped.barrier (h : Trapped A (a :: (l ++ [b]))) (zero : A 0)
    (ha : a.openBin) (hb : b.openBin) (x : 0 < a.x ∨ 0 < b.x) :
    ∃ c ∈ l, Wall A c := by
  have g := (good_cat.mp (good_cons.mp h.1).2).1
  apply Classical.byContradiction
  intro no
  have flex : ∀ c ∈ l, Loose A c := by
    intro c m
    apply Classical.byContradiction
    intro t
    have o : ¬ c.openBin := fun y => t (.inl (.inl y))
    exact no ⟨c,m,Bool.eq_false_iff.mpr (fun y => o (.inl y)),
      Nat.eq_zero_of_not_pos (fun p => o (.inr p)),isolated (g _ m) t⟩
  rcases x with x | x
  · exact (h.along (emptyLeft ha hb g flex)).lock
      (freeZero (a := a.put 0) zero (by simp) x rfl)
  · exact (h.along (emptyRight ha hb g flex)).lock
      (freeZero (a := b.put 0) zero (by simp) x rfl)

/-- In a trapped row a rigid bin must separate a marked bin from any other
unrestricted bin. This replaces the interval calculation in Lemma 6.5. -/
theorem Trapped.wall (h : Trapped A (a :: (l ++ [b]))) (zero : A 0)
    (ha : a.openBin) (hb : b.openBin) (x : 0 < a.x ∨ 0 < b.x) :
    ∃ c ∈ l, Iso A c.z := by
  obtain ⟨c,m,t⟩ := h.barrier zero ha hb x
  exact ⟨c,m,t.2.2⟩

end EqualEnds
