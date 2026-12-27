import ForbiddenGaps.PairBypass

/-!
# Right neighbor of a descent

Any neighbor other than a positive rigid LR slot permits draining
the descent without changing the final particle order.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}


/-- A flexible LR gap passes the load to the free slot just beyond it. -/
theorem past_flex (f : flex (one A) (B i)) (k : Linked true r)
    (h : Good (one A) (B i :: r)) (n : Nat) :
    ∃ s, Route (one A) (D n :: B i :: r) (D 0 :: B i :: s) ∧ shape r = shape s := by
  obtain ⟨Q,j,t,rfl⟩ := k.uncons
  simp only [good_cons] at h
  have e := emptyLeft (startsR A false n) (startsR A Q j)
    (l := [B i]) (by simp [h.1]) (by simp [f])
  exact ⟨g true Q (j+n) :: t,(e.post h.2.2).full,rfl⟩

/-- Right evacuation covers unrestricted, flexible, and zero gaps. -/
theorem evacuate (z : A 0) (k : Linked false (a :: r)) (h : Good (one A) (a :: r))
    (e : ¬ Hard A a) (n : Nat) :
    ∃ s, Route (one A) (D n :: a :: r) (D 0 :: s) ∧ shape (a :: r) = shape s := by
  by_cases b : Bond a
  · obtain ⟨i,rfl⟩ : ∃ i, a = B i := by
      rcases a with ⟨P,Q,i⟩
      exact ⟨i,by simp [Bond] at b; simp [b.1,b.2]⟩
    have kr := (linked_more.mp k).2
    have m : ∃ s, Route (one A) (D n :: B i :: r) (D 0 :: B i :: s) ∧ shape r = shape s := by
      cases i with
      | zero => exact bypass z _ kr (good_cons.mp h).2
      | succ i =>
        apply past_flex _ kr h
        exact Classical.byContradiction fun t => e ⟨b,Nat.zero_lt_succ _,t⟩
    obtain ⟨s,p,t⟩ := m
    exact ⟨_,p,congrArg (List.cons _) t⟩
  exact ⟨_,immediate (nonbond b A) (good_cons.mp h).2 n,rfl⟩

end TwoRules
