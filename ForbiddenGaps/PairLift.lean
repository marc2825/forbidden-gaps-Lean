import ForbiddenGaps.PairPaint

/-!
# Path lifting with fixed color order

Every edge surviving projection has a lift from any prescribed start.
All such lifts keep the list of filler colors in its original order.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}
variable {U V W L R : Word} {xs ys ls rs : List Bool}
variable {X Y Z H T : Painted} {a₁ a₂ : Tile}


/-- Erasing colors respects concatenation. -/
@[simp] theorem erase_cat (X Y : Painted) : erase (X ++ Y) = erase X ++ erase Y := by
  simp [erase]
/-- The color sequence respects concatenation. -/
@[simp] theorem colors_cat (X Y : Painted) : colors (X ++ Y) = colors X ++ colors Y := by
  simp [colors]
/-- A projected exchange of unlike symbols cannot exchange two colors. -/
theorem keep_colors (h : forget a₁ ≠ forget a₂) (T : Painted) :
    colors (a₁ :: a₂ :: T) = colors (a₂ :: a₁ :: T) := by
  cases a₁ <;> cases a₂ <;> simp_all [colors,color,forget]

/-- A swap in the base graph lifts from any chosen coloring. -/
theorem Swap.lift (s : Swap U V) (h : erase X = U) :
    ∃ Y, Swap X Y ∧ erase Y = V ∧ colors X = colors Y := by
  obtain ⟨L,R,a,b,e,rfl,rfl⟩ := swap_iff.mp s
  obtain ⟨H,S,rfl,p,q⟩ := List.map_eq_append_iff.mp h
  obtain ⟨x,T,rfl,g,t⟩ := List.map_eq_cons_iff.mp q
  obtain ⟨y,Z,rfl,d,f⟩ := List.map_eq_cons_iff.mp t
  have ne : forget x ≠ forget y := by rw [g,d]; exact e
  refine ⟨H ++ y :: x :: Z,(Swap.first _ _ _ (fun k => ne (congrArg forget k))).pre H,?_,?_⟩
  · simp [erase,p,d,g,f]
  · rw [colors_cat,colors_cat,keep_colors ne]

/-- Lift an entire projected path, including a path of length zero. -/
theorem Walk.lift (s : Reach (one A) U V) (h : erase X = U) :
    ∃ Y, Walk (Avoid A) X Y ∧ erase Y = V ∧ colors X = colors Y := by
  induction s generalizing X with
  | stay g => exact ⟨X,.stay (avoid_iff.mpr (h.symm ▸ g)),h,rfl⟩
  | edge g t p =>
    obtain ⟨Y,k,m,e⟩ := p.lift h
    exact ⟨Y,.edge (avoid_iff.mpr (h.symm ▸ g)) (avoid_iff.mpr (m.symm ▸ t)) k,m,e⟩
  | join _ _ ih jh =>
    obtain ⟨Y,p,e,t⟩ := ih h
    obtain ⟨Z,q,m,f⟩ := jh e
    exact ⟨Z,p.join q,m,t.trans f⟩

/-- An exchange of two fillers changes no projected symbol. It acts at
the cut immediately after the first of the two consecutive fillers. -/
theorem fill_step (H T : Painted) (e : x ≠ y) (A : Nat → Prop) :
    Reorder (Barrier A (code (erase (H ++ .fill x :: .fill y :: T))))
      (colors (H ++ .fill x :: .fill y :: T)) (colors (H ++ .fill y :: .fill x :: T)) := by
  rw [colors_cat,colors_cat]
  apply Reorder.step (colors H) (colors T) x y e
  intro b
  apply b.2.outside
  apply adjacent_iff.mp
  exact ⟨erase H,erase T,erase_cat H _,by rw [length_colors]⟩

/-- Each four-letter edge projects to a path and acts by a reordering
that avoids every jam cut of its starting vertex. -/
theorem Swap.down (s : Swap X Y) (g : Avoid A X) (t : Avoid A Y) :
    Reach (one A) (erase X) (erase Y) ∧
    Reorder (Barrier A (code (erase X))) (colors X) (colors Y) := by
  obtain ⟨H,T,x,y,e,rfl,rfl⟩ := swap_iff.mp s
  by_cases d : forget x = forget y
  · cases x <;> cases y <;> simp [forget] at d
    · exact False.elim (e (congrArg Tile.particle d))
    · refine ⟨?_,fill_step _ _ (by simpa using e) _⟩
      rw [erase_cat,erase_cat]
      have h := avoid_iff.mp g
      rw [erase_cat] at h
      exact .stay h
  · refine ⟨.edge (avoid_iff.mp g) (avoid_iff.mp t) ?_,?_⟩
    · rw [erase_cat,erase_cat]
      exact (Swap.first _ _ (erase T) d).pre _
    · rw [colors_cat,colors_cat,keep_colors d]
      exact .stay _

/-- Project an arbitrary path. Transport the set of protected cuts
along the first half before composing the color reorderings. -/
theorem Walk.down (s : Walk (Avoid A) X Y) :
    Reach (one A) (erase X) (erase Y) ∧
    Reorder (Barrier A (code (erase X))) (colors X) (colors Y) := by
  induction s with
  | stay g => exact ⟨.stay (avoid_iff.mp g),.stay _⟩
  | edge g t e => exact e.down g t
  | @join X Y Z _ _ ih jh =>
    have d : Barrier A (code (erase X)) = Barrier A (code (erase Y)) :=
      funext fun _ => propext ⟨ih.1.project.barrier,ih.1.project.back.barrier⟩
    exact ⟨ih.1.join jh.1,ih.2.join (by rw [d]; exact jh.2)⟩

end TwoRules
