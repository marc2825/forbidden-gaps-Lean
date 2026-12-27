import ForbiddenGaps.PairSplit

/-!
# Jams and their closedness

The local description has a nonempty list of rigid LR blocks. Each RL
separator is positive and is flanked immediately by two blocks. Thus
there are only L particles before the blocks and only R particles after.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}


/-- Jam pattern expressed directly on consecutive slots. -/
def Jam (A : Nat → Prop) (w : Row) :=
  (∃ a ∈ w, Hard A a) ∧ (∀ a ∈ w, Bond a → Hard A a) ∧
  (∀ a ∈ w, Down a → 0 < a.z) ∧ Guard A w

/-- Replace all nonboundary loads by zero, retaining the entire boundary data. -/
def mark (a : Gap) : Gap :=
  if (a.left = some false ∧ a.right = some true) ∨
    (a.left = some true ∧ a.right = some false) then a else a.put 0

/-- Nonboundaries have no mark. -/
theorem mark_free (e : ¬ Bond a) (d : ¬ Down a) : mark a = a.put 0 :=
  if_neg (fun h => h.elim e d)
/-- Marking preserves both orientations and all boundary loads. -/
theorem mark_data (h : mark a = mark b) :
    (Bond a ↔ Bond b) ∧ (Down a ↔ Down b) ∧ (Bond a ∨ Down a → a = b) := by
  have l : (mark a).left = a.left := by unfold mark; split <;> rfl
  have r : (mark a).right = a.right := by unfold mark; split <;> rfl
  rw [h] at l r
  have p : a.left = b.left := by rw [← l]; unfold mark; split <;> rfl
  have q : a.right = b.right := by rw [← r]; unfold mark; split <;> rfl
  have t : Bond a ↔ Bond b := by simp [Bond,p,q]
  have u : Down a ↔ Down b := by simp [Down,p,q]
  refine ⟨t,u,fun e => ?_⟩
  have f : Bond b ∨ Down b := e.imp t.mp u.mp
  unfold Bond Down at e f
  unfold mark at h
  rw [if_pos e,if_pos f] at h
  exact h

/-- A rigid block at a marked position stays identical. -/
theorem mark_hard (e : mark a = mark b) (h : Hard A a) : Hard A b :=
  (mark_data e).2.2 (.inl h.1) ▸ h
/-- Lift a marked occurrence back to its original slot. -/
theorem mark_member (e : u.map mark = v.map mark) (m : a ∈ u) :
    ∃ b ∈ v, mark b = mark a := List.mem_map.mp (e ▸ List.mem_map_of_mem m)
/-- Consecutive marked positions in one row correspond to consecutive
positions with the same marks in the other. -/
theorem mark_pair (e : u.map mark = (l ++ a :: b :: r).map mark) :
    ∃ s c d t, u = s ++ c :: d :: t ∧ mark c = mark a ∧ mark d = mark b := by
  rw [List.map_append] at e
  obtain ⟨s,t,rfl,_,f⟩ := List.map_eq_append_iff.mp e
  cases t with
  | nil => simp at f
  | cons c t =>
    cases t with
    | nil => simp at f
    | cons d t =>
      simp only [List.map_cons,List.cons.injEq] at f
      exact ⟨_,_,_,_,rfl,f.1,f.2.1⟩

/-- The jam test depends only on the marked row. -/
theorem Jam.marked (h : Jam A u) (e : u.map mark = v.map mark) : Jam A v := by
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨a,m,t⟩ := h.1
    obtain ⟨b,n,y⟩ := mark_member e m
    exact ⟨_,n,mark_hard y.symm t⟩
  · intro a m t
    obtain ⟨b,n,y⟩ := mark_member e.symm m
    exact mark_hard y (h.2.1 _ n ((mark_data y).1.mpr t))
  · intro a m t
    obtain ⟨b,n,y⟩ := mark_member e.symm m
    have k := (mark_data y.symm).2.2 (.inr t)
    subst b; exact h.2.2.1 _ n t
  · rintro l a b r rfl
    obtain ⟨s,c,d,t,rfl,p,q⟩ := mark_pair e
    have m := h.2.2.2 s c d t rfl
    exact ⟨fun x => mark_hard q (m.1 ((mark_data p).2.1.mpr x)),
      fun x => mark_hard p (m.2 ((mark_data q).2.1.mpr x))⟩

end TwoRules
