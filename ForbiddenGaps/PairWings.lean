import ForbiddenGaps.PairClosed

/-!
# The alternative to a jam at a minimum

A nonrigid or zero LR gap cannot abut a descent. The same argument
applies at each equal neighbor, so no other LR gap can occur.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}


/-- A row with no LR slot. -/
def Clear (w : Row) := ∀ a ∈ w, ¬ Bond a
/-- Every entry of a clear row is unrestricted. -/
theorem Clear.free (h : Clear w) (A : Nat → Prop) (m : a ∈ w) : a.free (one A) :=
  nonbond (h _ m) _
/-- A suffix after a nonhard slot ending at R has no constrained gap. -/
theorem right_clear (k : Linked none (l ++ a :: r)) (h : Guard A (l ++ a :: r))
    (e : a.right = some true) (d : ¬ Hard A a) : Clear r := by
  induction r generalizing l a with
  | nil => simp [Clear]
  | cons b r ih =>
    obtain ⟨x,p,q⟩ := k.near
    rw [e] at p; cases p
    have t : ¬ Bond b := by simp [Bond,q]
    have c : Clear r := by
      cases b with
      | mk P Q j =>
        change P = some true at q
        subst P
        cases Q with
        | none =>
          have s := k.rest
          have u := (linked_iff.mp s).2
          rcases u with m | ⟨y,p,v⟩
          · simp at m
          · simp at v
            simp [Clear,v.2]
        | some y =>
          cases y with
          | false => exact False.elim (d ((h l _ _ r rfl).2 ⟨rfl,rfl⟩))
          | true =>
            exact ih (l := l ++ [a]) (a := mid true true j)
              (by simpa) (by simpa) rfl (fun x => t x.1)
    simpa [Clear] using And.intro t c

/-- Reflecting a guarded layout preserves both neighbors of a descent. -/
theorem Guard.reflect (h : Guard A w) (g : Good (one A) w) : Guard A (mirror w) := by
  intro l a b r e
  have u := congrArg mirror e
  simp only [mirror_mirror,mirror_cat,mirror_head,List.append_assoc,List.singleton_append] at u
  have k := h (mirror r) (turn b) (turn a) (mirror l) u
  have t := g.mirror_ok
  rw [e] at t
  simp only [good_cat,good_cons] at t
  have v (c : Gap) (m : Down c) : Down (turn c) := by
    simp [Down,turn,neg,m.1,m.2]
  exact ⟨fun d => (turn_hard t.2.2.1).mp (k.2 (v a d)),
    fun d => (turn_hard t.2.1).mp (k.1 (v b d))⟩

/-- The unique nonhard bond at a minimum has clear wings. -/
theorem Least.wings (h : Least A (l ++ a :: r)) (z : A 0) (e : Bond a) (d : ¬ Hard A a) :
    Clear l ∧ Clear r := by
  refine ⟨?_,right_clear h.1 (h.guards z) e.2 d⟩
  have k := h.1.reflected
  have f := (h.guards z).reflect h.2.1
  simp only [mirror_cat,mirror_head,List.append_assoc,List.singleton_append] at k f
  have t := (good_cons.mp (good_cat.mp h.2.1).2).1
  have c := right_clear k f ((turn_bond a).mpr e).2 (fun y => d ((turn_hard t).mp y))
  intro b m n
  exact c (turn b) (List.mem_reverse.mpr (List.mem_map_of_mem m)) ((turn_bond b).mpr n)

/-- A minimum is a jam, clear, or has one nonhard bond. -/
theorem Least.options (h : Least A w) (z : A 0) :
    Jam A w ∨ Clear w ∨ ∃ l a r, w = l ++ a :: r ∧ Clear l ∧ Clear r ∧ Bond a ∧ ¬ Hard A a := by
  by_cases t : ∃ a ∈ w, Bond a
  · by_cases f : ∃ a ∈ w, Bond a ∧ ¬ Hard A a
    · obtain ⟨a,m,e,d⟩ := f
      obtain ⟨l,r,rfl,_⟩ := List.eq_append_cons_of_mem m
      exact .inr (.inr ⟨_,_,_,rfl,(h.wings z e d).1,(h.wings z e d).2,e,d⟩)
    obtain ⟨a,m,e⟩ := t
    have y : ∀ a ∈ w, Bond a → Hard A a :=
      fun b n d => Classical.byContradiction fun s => f ⟨b,n,d,s⟩
    exact .inl ⟨⟨a,m,y _ m e⟩,y,(fun _ => h.positive z),h.guards z⟩
  exact .inr (.inl (fun a m e => t ⟨a,m,e⟩))

end TwoRules
