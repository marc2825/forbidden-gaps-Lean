import ForbiddenGaps.PairLow

/-!
# A local argument at a maximal exterior load

A contact in a full-graph optimum can be flipped. A positive neighboring
interior load would then be positive at a nonboundary in one of the two
optima, which is impossible.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

/-- A gap with a left neighbor occurs after the first gap. -/
theorem after_first (h : Linked none w) (m : a ∈ w) (n : a.left ≠ none) :
    a ∈ w.tail := by
  cases w with
  | nil => contradiction
  | cons b r =>
    rcases List.mem_cons.mp m with e | e
    · subst a; exact False.elim (n h.head)
    · exact e

/-- A positive gap after the first position has distinct particle ends
at any optimum. -/
theorem Optimal.boundary (o : Optimal F true w) (f : Fluid F) (m : a ∈ w)
    (s : a.left ≠ none) (h : 0 < a.z) : a.boundary :=
  (o.normal f).positive (after_first o.2.1 m s) h

/-- With only two species, changing either endpoint of a boundary
turns it into an unrestricted gap. -/
theorem left_change (h : (g P x i).boundary) (e : x ≠ y) : (g P y i).free F := by
  apply free_of_not
  rcases P with _|(_|_) <;> cases x <;> cases y <;> simp_all [Gap.boundary]

/-- The same fact when the left endpoint changes. -/
theorem right_change (h : (g x Q i).boundary) (e : x ≠ y) : (g y Q i).free F := by
  apply free_of_not
  rcases Q with _|(_|_) <;> cases x <;> cases y <;> simp_all [Gap.boundary]

/-- Flip an exposed contact without sacrificing the maximal initial load. -/
theorem Optimal.turn (o : Optimal F true
    (l ++ g P x i :: mid x y 0 :: g y Q j :: r)) (c : Contact F) (h : Fluid F) (e : x ≠ y) :
    Optimal F true (l ++ g P y i :: mid y x 0 :: g x Q j :: r) := by
  have a : ok F (g P y i) := by
    by_cases t : P = none
    · subst P; trivial
    cases i with
    | zero => exact c.good _ _
    | succ i =>
      exact (left_change (o.boundary h (a := g P x (i+1)) (by simp) t
        (Nat.succ_pos _)) e).good
  have b : ok F (g x Q j) := by
    cases j with
    | zero => exact c.good _ _
    | succ j =>
      exact (right_change (o.boundary h (a := g y Q (j+1)) (by simp) (by simp)
        (Nat.succ_pos _)) (Ne.symm e)).good
  have g := o.1
  simp only [good_cat,good_cons] at g
  have t : Good F (l ++ Gap.mk P y i :: mid y x 0 :: Gap.mk x Q j :: r) := by
    simp only [good_cat,good_cons]
    exact ⟨g.1,a,c.good _ _,b,g.2.2.2.2⟩
  apply o.along (.edge o.1 t (.flip l P Q x y i j r e rfl))
  cases l <;> simp [load]

/-- The load directly to the right of an exposed contact must vanish. -/
theorem Optimal.next_zero (o : Optimal F true
    (l ++ g P x i :: mid x y 0 :: g y Q j :: r)) (c : Contact F) (h : Fluid F) (e : x ≠ y) :
    j = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro pos
  have a := o.boundary h (a := g y Q j) (by simp) (by simp) pos
  have b := (o.turn c h e).boundary h (a := g x Q j) (by simp) (by simp) pos
  rcases Q with _|(_|_) <;> cases x <;> cases y <;> simp_all [Gap.boundary]

/-- The same conclusion holds to the left unless the gap is exterior. -/
theorem Optimal.prev_zero (o : Optimal F true
    (l ++ g P x i :: mid x y 0 :: g y Q j :: r)) (c : Contact F) (h : Fluid F) (e : x ≠ y)
    (t : P ≠ none) : i = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro pos
  have a := o.boundary h (a := g P x i) (by simp) t pos
  have b := (o.turn c h e).boundary h (a := g P y i) (by simp) t pos
  rcases P with _|(_|_) <;> cases x <;> cases y <;> simp_all [Gap.boundary]

/-- An internal gap has a preceding and a following gap with matching
endpoints. -/
theorem Linked.around (h : Linked none (l ++ mid x y n :: r)) :
    (∃ s P i, l = s ++ [g P x i]) ∧ (∃ Q j t, r = g y Q j :: t) := by
  constructor
  · have ne : l ≠ [] := by intro e; subst l; simp at h
    obtain ⟨s,⟨P,T,i⟩,rfl⟩ := last_gap ne
    rw [List.append_assoc,List.singleton_append] at h
    obtain ⟨a,b,c⟩ := h.near
    change T = some a at b
    change some x = some a at c
    exact ⟨s,P,i,by rw [b,Option.some.inj c]⟩
  · cases r with
    | nil => have t := h.final; contradiction
    | cons a r =>
      obtain ⟨p,t,m⟩ := h.near
      cases a with
      | mk P Q j =>
        change some y = some p at t
        change P = some p at m
        exact ⟨Q,j,r,by rw [m,Option.some.inj t]⟩

end TwoRules
