import ForbiddenGaps.PairLift

/-!
# Realizing color changes on actual words

A path to a meeting lifts without changing the colors. Swap there,
then lift the reversed path from the new coloring.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}
variable {U V W L R : Word} {xs ys ls rs : List Bool}
variable {X Y Z H T : Painted} {a₁ a₂ : Tile}


/-- Align the visible adjacent pair with its position in the color list. -/
theorem exchange_here (g : Avoid A X) (h : Adjacent (erase X) (ls.length+1))
    (d : colors X = ls ++ x :: y :: rs) (e : x ≠ y) :
    ∃ Y, Walk (Avoid A) X Y ∧ erase Y = erase X ∧ colors Y = ls ++ y :: x :: rs := by
  obtain ⟨L,R,q,t⟩ := h
  obtain ⟨H,S,rfl,p,b⟩ := List.map_eq_append_iff.mp q
  obtain ⟨a,U,rfl,m,k⟩ := List.map_eq_cons_iff.mp b
  obtain ⟨c,T,rfl,n,_⟩ := List.map_eq_cons_iff.mp k
  obtain ⟨u,rfl⟩ := filler_of m
  obtain ⟨v,rfl⟩ := filler_of n
  have len : (colors H).length = ls.length := by
    rw [length_colors,erase,p]
    omega
  rw [colors_cat] at d
  obtain ⟨s,r⟩ := List.append_inj d len
  change u :: v :: colors T = x :: y :: rs at r
  simp only [List.cons.injEq] at r
  rcases r with ⟨a,b,c⟩
  subst u v rs
  have same : erase (H ++ .fill y :: .fill x :: T) = erase (H ++ .fill x :: .fill y :: T) := by
    rw [erase_cat,erase_cat]; rfl
  have f := avoid_iff.mpr (same.symm ▸ avoid_iff.mp g)
  exact ⟨_,.edge g f ((Swap.first _ _ T (by simp [e])).pre H),same,by rw [colors_cat,s]; rfl⟩

/-- Realize one permitted change and return to the original projected
word. Only the chosen neighboring colors in the ordered list change. -/
theorem exchange (z : A 0) (g : Avoid A X) (d : colors X = ls ++ x :: y :: rs)
    (e : x ≠ y) (t : ¬ Barrier A (code (erase X)) (ls.length+1)) :
    ∃ Y, Walk (Avoid A) X Y ∧ erase Y = erase X ∧ colors Y = ls ++ y :: x :: rs := by
  have f : ls.length+1 < load (code (erase X)) := by
    rw [← count_read,code,read_scan,← length_colors,d]
    simp
  obtain ⟨v,p,b⟩ := (meet_iff z ((legal_code _).mp (avoid_iff.mp g))
    (scan_link _ _) (Nat.zero_lt_succ _) f).mpr t
  have a := p.reading (scan_link _ _)
  rw [code,read_scan] at a
  obtain ⟨U,s,h,u⟩ := a.lift (X := X) rfl
  obtain ⟨V,w,i,j⟩ := exchange_here s.ends.2 (by rw [h]; exact b.adjacent) (u.symm.trans d) e
  obtain ⟨Y,q,y₁,y₂⟩ := a.back.lift (i.trans h)
  exact ⟨Y,(s.join w).join q,y₁,y₂.symm.trans j⟩

/-- Realize any allowed reordering at a fixed projected word. -/
theorem Reorder.realize (z : A 0) (h : Reorder (Barrier A (code U)) xs ys)
    (g : Avoid A X) (f : erase X = U) (t : colors X = xs) :
    ∃ Y, Walk (Avoid A) X Y ∧ erase Y = U ∧ colors Y = ys := by
  induction h generalizing X with
  | stay => exact ⟨_,.stay g,f,t⟩
  | step l r a b e m =>
    subst U
    exact exchange z g t e m
  | join _ _ ih jh =>
    obtain ⟨Y,p,q,d⟩ := ih g f t
    obtain ⟨Z,i,j,k⟩ := jh p.ends.2 q d
    exact ⟨_,p.join i,j,k⟩

end TwoRules
