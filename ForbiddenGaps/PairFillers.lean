import ForbiddenGaps.PairDye

/-!
# Two filler letters

Paper I, full Proposition 6.8. This statement uses literal words and
forbidden factors. No normal-form or component theorem is assumed.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}
variable {U V W L R : Word} {xs ys ls rs : List Bool}
variable {X Y Z H T : Painted} {a₁ a₂ : Tile}


/-- Path lifting separates the projected path from the permissible
reorderings of the color list. This version also derives equal content. -/
theorem reach_painted (z : A 0) (g : Avoid A X) :
    Walk (Avoid A) X Y ↔ Reach (one A) (erase X) (erase Y) ∧
      Reorder (Barrier A (code (erase X))) (colors X) (colors Y) := by
  refine ⟨Walk.down,?_⟩
  rintro ⟨p,q⟩
  obtain ⟨T,t,m,e⟩ := q.realize z g rfl rfl
  obtain ⟨Z,u,f,d⟩ := p.lift m
  have h := recover f (d.symm.trans e)
  subst Z
  exact t.join u

/-- Full Proposition 6.8 for arbitrary allowed lengths containing zero.
At fixed content, the projected component and, in a jam, the counts of
the second filler in corresponding chambers are necessary and sufficient. -/
theorem two_fillers (z : A 0) (e : X.Perm Y) (g : Avoid A X) (h : Avoid A Y) :
    Walk (Avoid A) X Y ↔ Reach (one A) (erase X) (erase Y) ∧
      (Jam A (code (erase X)) →
        Chambers (Cut A (code (erase X))) (colors X) (colors Y)) := by
  have p : (colors X).Perm (colors Y) := e.filterMap color
  have end_legal := avoid_iff.mp h
  rw [reach_painted z g]
  have eq (j : Jam A (code (erase X))) :
      Barrier A (code (erase X)) = Cut A (code (erase X)) :=
    funext fun _ => propext ⟨And.right,fun k => ⟨j,k⟩⟩
  constructor
  · rintro ⟨u,t⟩
    refine ⟨u,fun j => ?_⟩
    rw [eq j] at t
    exact t.chambers
  · rintro ⟨u,t⟩
    refine ⟨u.join (.stay end_legal),?_⟩
    by_cases j : Jam A (code (erase X))
    · rw [eq j]; exact (t j).reorder p
    exact reorder_of_cuts p (fun _ b => False.elim (j b.1))

/-- The forbidden-set notation of the manuscript. -/
theorem two_fillers_forbidden {K : Nat → Prop} (z : ¬ K 0)
    (e : X.Perm Y) (g : Avoid (fun k => ¬ K k) X) (h : Avoid (fun k => ¬ K k) Y) :
    let A := fun k => ¬ K k
    Walk (Avoid A) X Y ↔ Reach (one A) (erase X) (erase Y) ∧
      (Jam A (code (erase X)) →
        Chambers (Cut A (code (erase X))) (colors X) (colors Y)) :=
  two_fillers (A := fun k => ¬ K k) z e g h

end TwoRules
