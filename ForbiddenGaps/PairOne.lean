import ForbiddenGaps.PairTheorem

/-!
# Single ordered rule and chamber boundaries

The gap between L and R is the only constrained slot. A positive
isolated such slot is the interior of a block in a jam.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}


/-- Single allowed set on LR, with no RL restriction. -/
abbrev one (A : Nat → Prop) : Rules := ⟨A,fun _ => True⟩
abbrev B := mid false true
abbrev D := mid true false
/-- A constrained slot. -/
def Bond (a : Gap) := a.left = some false ∧ a.right = some true
/-- A descent in the particle order. -/
def Down (a : Gap) := a.left = some true ∧ a.right = some false
/-- A positive rigid LR slot. -/
def Hard (A : Nat → Prop) (a : Gap) := Bond a ∧ 0 < a.z ∧ ¬ a.flex (one A)
/-- Every unconstrained gap is free, including each descent. -/
theorem nonbond (h : ¬ Bond a) (A : Nat → Prop) : free (one A) a := by
  rcases a with ⟨_|(_|_),_|(_|_),z⟩ <;> simp_all [Bond,free,allow]
/-- The only constraint is the prescribed set A. -/
theorem Bond.allowance (h : Bond a) (n : Nat) : a.allow (one A) n = A n := by
  simp [Gap.allow,h.1,h.2]
/-- The hard slots in a legal row are exactly the positive isolated bonds. -/
theorem hard_iff (h : a.ok (one A)) :
    Hard A a ↔ Bond a ∧ 0 < a.z ∧ Isolated A a.z := by
  constructor
  · rintro ⟨e,p,t⟩
    have k (i : Nat) := e.allowance (A := A) i
    refine ⟨e,p,(k _).mp h,fun y => t (.inl ((k _).mpr y)),.inr fun y => ?_⟩
    refine t (.inr ⟨a.put (a.z-1),?_,(k _).mpr y⟩)
    cases a; simp [put,up] at p ⊢; omega
  · rintro ⟨e,p,_,t,d⟩
    refine ⟨e,p,?_⟩
    rintro (y | ⟨b,rfl,y⟩)
    · exact t ((e.allowance _).mp y)
    · simp [up] at d
      exact d ((e.allowance b.z).mp y)

/-- Drop a prefix from a linked row, exposing the new initial endpoint. -/
theorem Linked.rest (h : Linked P (l ++ a :: r)) : Linked a.left (a :: r) := by
  induction l generalizing P with
  | nil => simpa [h.head] using h
  | cons b l ih =>
    rcases (linked_iff.mp h).2 with e | ⟨_,_,k⟩
    · simp at e
    · exact ih k

/-- Split off the next gap of a linked nonempty suffix. -/
theorem Linked.uncons (h : Linked P r) : ∃ Q j t, r = g P Q j :: t := by
  cases h with
  | last => exact ⟨_,_,[],rfl⟩
  | next => exact ⟨_,_,_,rfl⟩

/-- Only the loads can differ. -/
def shape (w : Row) := w.map (fun a => (a.left,a.right))
/-- Identical endpoint data give identical skeletons. -/
theorem shape_sk (h : shape u = shape v) : sk u = sk v := by
  have e := congrArg (List.filterMap Prod.snd) h
  simpa [shape,sk,List.filterMap_map] using e

/-- A gap starting at R is unrestricted. -/
theorem startsR (A : Nat → Prop) (Q : Option Bool) (n : Nat) :
    (g true Q n).free (one A) := nonbond (by simp [Bond]) _
/-- A gap ending at L is unrestricted. -/
theorem endsL (A : Nat → Prop) (P : Option Bool) (n : Nat) :
    (g P false n).free (one A) := nonbond (by simp [Bond]) _
/-- Every legal contact RL can be sorted. This frees both flanks. -/
theorem sortRL (h : A 0) (g₁ : ok (one A) (g P true i)) (g₂ : ok (one A) (g false Q j))
    (e : Good (one A) r) :
    Route (one A) (g P true i :: D 0 :: g false Q j :: r)
      (g P false i :: B 0 :: g true Q j :: r) := by
  exact .edge (by simp [g₁,g₂,e,(endsL A true 0).good])
    (by simp [(endsL A P i).good,show ok (one A) (B 0) from h,(startsR A Q j).good,e])
    (.flip [] P Q true false _ _ _ (by decide) rfl)

end TwoRules
