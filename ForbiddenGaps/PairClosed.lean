import ForbiddenGaps.PairJam

/-!
# Invariance of jam chambers

At either orientation of a slide, both touched gaps are flexible.
This rules out both the rigid bonds and their adjacent separators.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}


/-- Altering the load of an unmarked entry leaves its mark unchanged. -/
theorem mark_put (e : ¬ Bond a) (d : ¬ Down a) (n : Nat) : mark a = mark (a.put n) := by
  rw [mark_free e d,mark_free (a := a.put n) e d]
  rfl
/-- Any two successive flexible entries in a jam are unmarked. -/
theorem Jam.mobile_pair (h : Jam A (l ++ a :: b :: r))
    (u : a.flex (one A)) (v : b.flex (one A)) (i j : Nat) :
    Jam A (l ++ a.put i :: b.put j :: r) := by
  have e := h.2.2.2 l a b r rfl
  have p := mark_put (fun y => (h.2.1 a (by simp) y).2.2 u) (fun y => (e.1 y).2.2 v) i
  have q := mark_put (fun y => (h.2.1 b (by simp) y).2.2 v) (fun y => (e.2 y).2.2 u) j
  exact h.marked (by simp [p,q])

/-- A slide cannot remove a jam in either direction. -/
theorem Step.jammed (s : Step false u v) (g : Good (one A) u) (k : Good (one A) v) :
    Jam A u ↔ Jam A v := by
  induction s with
  | rev _ ih => exact (ih k g).symm
  | flip _ _ _ _ _ _ _ _ _ h => contradiction
  | slide l a b r =>
    simp only [good_cat,good_cons] at g k
    exact ⟨fun e => e.mobile_pair (.inl k.2.1) (.inr ⟨b,rfl,k.2.2.1⟩) (a.z+1) b.z,
      fun e => e.mobile_pair (.inr ⟨a,rfl,g.2.1⟩) (.inl g.2.2.1) a.z (b.z+1)⟩

/-- A jam has no contact of unlike species. -/
theorem Jam.no_contact (h : Jam A w) (m : mid x y 0 ∈ w) (e : x ≠ y) : False := by
  cases x <;> cases y
  · contradiction
  · exact Nat.not_lt_zero _ (h.2.1 _ m ⟨rfl,rfl⟩).2.1
  · exact Nat.not_lt_zero _ (h.2.2.1 _ m ⟨rfl,rfl⟩)
  · contradiction
/-- A flip can have no jam endpoint. -/
theorem Step.no_flip (s : Step true u v) (A : Nat → Prop) :
    Step false u v ∨ (¬ Jam A u ∧ ¬ Jam A v) := by
  induction s with
  | slide => exact .inl (.slide _ _ _ _)
  | flip l P Q x y i j r e _ =>
    exact .inr ⟨fun h => h.no_contact (by simp) e,fun h => h.no_contact (by simp) (Ne.symm e)⟩
  | rev _ ih => exact ih.imp Step.rev And.symm
/-- A path beginning in a jam remains a slide path in a jam. -/
theorem Path.closed (s : Route (one A) u v) (h : Jam A u) :
    Jam A v ∧ Slides (one A) u v := by
  induction s with
  | stay g => exact ⟨h,.stay g⟩
  | edge g k t =>
    rcases t.no_flip A with e | e
    · exact ⟨(e.jammed g k).mp h,.edge g k e⟩
    exact False.elim (e.1 h)
  | join _ _ ih jh =>
    obtain ⟨a,b⟩ := ih h
    obtain ⟨c,d⟩ := jh a
    exact ⟨c,b.join d⟩
/-- Only jam cuts restrict the order of the fillers. -/
def Barrier (A : Nat → Prop) (w : Row) (k : Nat) := Jam A w ∧ Cut A w k
/-- Each jam delimiter retains its filler index along every path. -/
theorem Path.barrier (s : Route (one A) u v) (h : Barrier A u k) : Barrier A v k :=
  ⟨(s.closed h.1).1,(s.closed h.1).2.cut h.2⟩

end TwoRules
