import ForbiddenGaps.PairMirror

/-!
# Least inversion representatives

At a minimum, RL is always separated. Evacuation on either side
would create a contact without changing the final skeleton.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}


/-- Number of R-before-L pairs in a skeleton. -/
def inversions : List Bool → Nat
  | [] => 0
  | true :: s => s.count false + inversions s
  | false :: s => inversions s
/-- A single sorting exchange removes one inversion in any context. -/
theorem drop_one (l r : List Bool) :
    inversions (l ++ true :: false :: r) = inversions (l ++ false :: true :: r) + 1 := by
  induction l with
  | nil => simp [inversions]; omega
  | cons x s ih => cases x <;> simp [inversions,ih] <;> omega
/-- Minimize inversion count in the full component. -/
def Least (A : Nat → Prop) (w : Row) := Linked none w ∧ Good (one A) w ∧
  ∀ v, Route (one A) w v → inversions (sk w) ≤ inversions (sk v)
/-- Every word has a minimum reachable by a legal path. -/
theorem least_exists (k : Linked none w) (h : Good (one A) w) :
    ∃ u, Route (one A) w u ∧ Least A u := by
  obtain ⟨u,s,t⟩ := minimize h (fun v => inversions (sk v)) true
  exact ⟨u,s,s.linked k,s.ends.2,fun _ p => t _ (s.join p)⟩
/-- Reaching a row of the same shape preserves minimality. -/
theorem Least.still (h : Least A u) (s : Route (one A) u v)
    (e : shape u = shape v) : Least A v :=
  ⟨s.linked h.1,s.ends.2,fun _ p => shape_sk e ▸ h.2.2 _ (s.join p)⟩

/-- A minimum has no RL contact. -/
theorem Least.no_zero (z : A 0) (h : Least A (l ++ D 0 :: r)) : False := by
  obtain ⟨⟨s,P,i,rfl⟩,⟨Q,j,t,rfl⟩⟩ := h.1.around
  simp only [List.append_assoc,List.singleton_append] at h
  have good := h.2.1
  simp only [good_cat,good_cons] at good
  have p := (sortRL z good.2.1 good.2.2.2.1 good.2.2.2.2).pre good.1
  have e := h.2.2 _ p
  simp only [sk_cat,show ∀ (P : Option Bool) (x : Bool) i r,
      sk (g P x i :: r) = x :: sk r from fun _ _ _ _ => rfl] at e
  have eq : sk (g true Q j :: t) = sk (g false Q j :: t) := rfl
  rw [eq,drop_one] at e
  omega

/-- Every RL slot of a minimum is positive. -/
theorem Least.positive (z : A 0) (h : Least A w) (m : a ∈ w) (t : Down a) : 0 < a.z := by
  rcases a with ⟨P,Q,n⟩
  simp [Down] at t
  obtain ⟨rfl,rfl⟩ := t
  obtain ⟨l,r,rfl,_⟩ := List.eq_append_cons_of_mem m
  cases n with
  | zero => exact False.elim (h.no_zero z)
  | succ n => exact Nat.zero_lt_succ _

/-- In a minimum both neighbors of every descent are rigid positive bonds. -/
def Guard (A : Nat → Prop) (w : Row) :=
  ∀ l a b r, w = l ++ a :: b :: r → (Down a → Hard A b) ∧ (Down b → Hard A a)

/-- Expose the changed part of a reflected row back in its original order. -/
theorem evacuate_left (z : A 0) (k : Linked none (l ++ a :: D n :: r))
    (h : Good (one A) (l ++ a :: D n :: r)) (e : ¬ Hard A a) :
    ∃ s, Route (one A) (l ++ a :: D n :: r) (s ++ D 0 :: r) ∧
      shape (l ++ [a]) = shape s := by
  have t := k.reflected
  have v := h.mirror_ok
  simp only [mirror_cat,mirror_head,List.append_assoc,List.singleton_append,
    show turn (D n) = D n from rfl] at t v
  have eq : Linked true (D n :: turn a :: mirror l) := t.rest
  have y := (linked_more.mp eq).2
  have g := (good_cat.mp v)
  have d := (good_cons.mp g.2).2
  obtain ⟨s,p,f⟩ := evacuate z y d (fun b => e ((turn_hard
    (good_cons.mp (good_cat.mp h).2).1).mp b)) n
  refine ⟨mirror s,?_,?_⟩
  · simpa only [mirror_cat,mirror_head,mirror_mirror,List.append_assoc,List.singleton_append,
      turn_twice,show turn (D n) = D n from rfl,show turn (D 0) = D 0 from rfl] using
      (p.pre g.1).reflect
  · simpa using shape_mirror f

/-- At an inversion minimum, every descent has the two required guards. -/
theorem Least.guards (z : A 0) (h : Least A w) : Guard A w := by
  rintro l a b r rfl
  constructor
  · intro d
    obtain ⟨n,rfl⟩ : ∃ n, a = D n := by
      rcases a with ⟨P,Q,n⟩; simp [Down] at d; exact ⟨n,by simp [d.1,d.2]⟩
    apply Classical.byContradiction
    intro e
    have k : Linked true (D n :: b :: r) := h.1.rest
    have g := good_cons.mp (good_cat.mp h.2.1).2
    obtain ⟨s,p,f⟩ := evacuate z (linked_more.mp k).2 g.2 e n
    refine (h.still (p.pre (good_cat.mp h.2.1).1) ?_).no_zero z
    simp [shape] at f ⊢
    exact f
  · intro d
    obtain ⟨n,rfl⟩ : ∃ n, b = D n := by
      rcases b with ⟨P,Q,n⟩; simp [Down] at d; exact ⟨n,by simp [d.1,d.2]⟩
    apply Classical.byContradiction
    intro e
    obtain ⟨s,p,f⟩ := evacuate_left z h.1 h.2.1 e
    refine (h.still p ?_).no_zero z
    rw [show l ++ a :: D n :: r = (l ++ [a]) ++ D n :: r by simp]
    simp only [shape,List.map_append] at f ⊢
    rw [f]; rfl

end TwoRules
