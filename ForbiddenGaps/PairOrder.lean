import ForbiddenGaps.PairMeeting

/-!
# Adjacent exchanges subject to fixed cuts

An exchange after the kth color changes the prefix counts only at k.
The converse is proved by extracting a desired first occurrence.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}
variable {α : Type} {X Y Z : List α} {C : Nat → Prop} {xs ys ts ls rs : List Bool}


/-- Color sequences related by adjacent exchanges avoiding C. -/
inductive Reorder (C : Nat → Prop) : List α → List α → Prop where
  | stay (s) : Reorder C s s
  | step (l r) (a b : α) (e : a ≠ b) (h : ¬ C (l.length + 1)) :
      Reorder C (l ++ a :: b :: r) (l ++ b :: a :: r)
  | join {u v w} : Reorder C u v → Reorder C v w → Reorder C u w

/-- Admissible exchanges preserve the full multiset. -/
theorem Reorder.perm (h : Reorder C X Y) : X.Perm Y := by
  induction h with
  | stay => exact .refl _
  | step l r a b => exact List.Perm.append_left l (.swap b a r)
  | join _ _ ih jh => exact ih.trans jh

/-- Prefix multisets at the specified cuts are invariant. -/
theorem Reorder.at_cut (h : Reorder C X Y) (c : C k) : (X.take k).Perm (Y.take k) := by
  induction h with
  | stay => exact .refl _
  | join _ _ ih jh => exact ih.trans jh
  | step l r a b _ n =>
    by_cases p : k ≤ l.length
    · rw [List.take_append_of_le_length p,List.take_append_of_le_length p]
    have e : k ≠ l.length + 1 := fun t => n (t ▸ c)
    obtain ⟨m,y⟩ : ∃ m, k = l.length + (m+2) := ⟨k-l.length-2,by omega⟩
    rw [y,List.take_length_add_append,List.take_length_add_append]
    exact List.Perm.append_left l (.swap b a (r.take m))

/-- A fixed first letter shifts all subsequent cuts by one. -/
theorem Reorder.cons (a : α) (h : Reorder (fun k => C (k+1)) X Y) :
    Reorder C (a :: X) (a :: Y) := by
  induction h with
  | stay => exact .stay _
  | step l r b c d t => exact .step (a :: l) r b c d t
  | join _ _ ih jh => exact .join ih jh

/-- Pull a first occurrence across a segment without internal cuts. -/
theorem extract {x : α} (e : x ∉ X) (h : ∀ k, 0 < k → k ≤ X.length → ¬ C k)
    (Y : List α) : Reorder C (X ++ x :: Y) (x :: (X ++ Y)) := by
  induction X generalizing C with
  | nil => exact .stay _
  | cons y X ih =>
    simp at e
    refine .join (Reorder.cons y (ih e.2 ?_)) (.step [] (X ++ Y) y x (Ne.symm e.1) ?_)
    · intro k _ p; exact h _ (Nat.zero_lt_succ _) (Nat.succ_le_succ p)
    · exact h _ (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)

/-- Split at the first occurrence, retaining a witness that the prefix
contains no copy of that letter. -/
theorem split_first {x : α} (m : x ∈ X) : ∃ l r, X = l ++ x :: r ∧ x ∉ l := by
  induction X with
  | nil => contradiction
  | cons y X ih =>
    by_cases e : x = y
    · subst y; exact ⟨[],X,rfl,by simp⟩
    obtain ⟨l,r,rfl,t⟩ := ih ((List.mem_cons.mp m).resolve_left e)
    exact ⟨y :: l,r,rfl,by simp [e,t]⟩

/-- Prefix permutations and equal total content suffice for arbitrary
alphabets, including two colors. -/
theorem reorder_of_cuts (p : X.Perm Y) (h : ∀ k, C k → (X.take k).Perm (Y.take k)) :
    Reorder C X Y := by
  induction Y generalizing X C with
  | nil => have e := p.length_eq; simp at e; subst X; exact .stay _
  | cons y Y ih =>
    obtain ⟨l,r,rfl,e⟩ := split_first (p.mem_iff.mpr (show y ∈ y :: Y by simp))
    have t : ∀ k, 0 < k → k ≤ l.length → ¬ C k := by
      intro k a b d
      have m := h k d
      rw [List.take_append_of_le_length b] at m
      apply e
      apply List.mem_of_mem_take
      apply m.mem_iff.mpr
      cases k with
      | zero => contradiction
      | succ => simp
    have u := extract e t r
    refine .join u (Reorder.cons y (ih (u.perm.symm.trans p).cons_inv ?_))
    intro k d
    exact ((u.at_cut d).symm.trans (h (k+1) d)).cons_inv

end TwoRules
