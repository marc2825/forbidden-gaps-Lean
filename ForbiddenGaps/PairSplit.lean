import ForbiddenGaps.PairMinimum

/-!
# Splitting a slide path at a rigid gap

A slide cannot touch a hard slot. The two prefix totals on its sides
are the natural coordinates for the chamber cuts.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}

/-- In each orientation a slide replaces two flexible gaps and works in
any surrounding context. -/
theorem Step.localPair (s : Step false u v) (g : Good F u) (t : Good F v) :
    ∃ l a b c d r, u = l ++ a :: b :: r ∧ v = l ++ c :: d :: r ∧
      flex F a ∧ flex F b ∧ flex F c ∧ flex F d ∧
      ∀ x y : Row, Step false (x ++ a :: b :: y) (x ++ c :: d :: y) := by
  induction s with
  | flip _ _ _ _ _ _ _ _ _ h => contradiction
  | slide l a b r =>
    simp only [good_cat,good_cons] at g t
    exact ⟨l,a,b.up,a.up,b,r,rfl,rfl,.inl t.2.1,.inr ⟨b,rfl,t.2.2.1⟩,
      .inr ⟨a,rfl,g.2.1⟩,.inl g.2.2.1,fun _ _ => .slide _ _ _ _⟩
  | rev _ ih =>
    obtain ⟨l,a,b,c,d,r,hu,hv,ha,hb,hc,hd,h⟩ := ih t g
    exact ⟨l,c,d,a,b,r,hv,hu,hc,hd,ha,hb,fun x y => (h x y).rev⟩

/-- F single slide leaves the two sides of a rigid gap independent. -/
theorem Step.splitAtWall (s : Step false (l ++ c :: r) v)
    (g : Good F (l ++ c :: r)) (t : Good F v) (rigid : ¬ flex F c) :
    ∃ x y, v = x ++ c :: y ∧ Slides F l x ∧ Slides F r y := by
  obtain ⟨p,a,b,d,e,q,eq,rfl,ha,hb,_,_,step⟩ := s.localPair g t
  rcases List.append_eq_append_iff.mp eq with ⟨u,rfl,h⟩ | ⟨u,rfl,h⟩
  · cases u with
    | nil =>
      simp at h
      exact False.elim (rigid (h.1.symm ▸ ha))
    | cons k u =>
      simp at h
      obtain ⟨rfl,rfl⟩ := h
      simp only [good_cat,good_cons] at g t
      exact ⟨l,u ++ d :: e :: q,by simp,.stay g.1,
        .edge (by simpa only [good_cat,good_cons] using g.2.2)
          (by simp only [good_cat,good_cons]; exact ⟨t.1.2.2,t.2⟩) (step _ _)⟩
  · cases u with
    | nil =>
      simp at h
      exact False.elim (rigid (h.1 ▸ ha))
    | cons k u =>
      cases u with
      | nil =>
        simp at h
        exact False.elim (rigid (h.2.1 ▸ hb))
      | cons k' u =>
        simp at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        simp only [good_cat,good_cons] at g t
        exact ⟨p ++ d :: e :: u,r,by simp,
          .edge (by simpa only [good_cat,good_cons] using g.1) (by simp [t.1,t.2.1,t.2.2.1,t.2.2.2.1]) (step _ _),.stay g.2.2⟩

/-- F whole slide path factors at a rigid gap. -/
theorem Path.splitAtWall (s : Slides F u v) (eq : u = l ++ c :: r) (rigid : ¬ flex F c) :
    ∃ x y, v = x ++ c :: y ∧ Slides F l x ∧ Slides F r y := by
  induction s generalizing l r with
  | stay g =>
    subst_vars
    simp only [good_cat,good_cons] at g
    exact ⟨l,r,rfl,.stay g.1,.stay g.2.2⟩
  | edge g t h =>
    subst_vars
    exact h.splitAtWall g t rigid
  | join _ _ ih jh =>
    obtain ⟨l',r',h,p,q⟩ := ih eq
    obtain ⟨x,y,t,i,j⟩ := jh h
    exact ⟨x,y,t,p.join i,q.join j⟩


/-- A chamber delimiter, indexed by the number of fillers to its left.
Both ends of each positive rigid bond contribute a delimiter. -/
def Cut (A : Nat → Prop) (w : Row) (k : Nat) :=
  ∃ l a r, w = l ++ a :: r ∧ Hard A a ∧ (k = load l ∨ k = load l + a.z)
/-- A cut at any hard slot is invariant under slides. -/
theorem Path.cut (s : Slides (one A) u v) (h : Cut A u k) : Cut A v k := by
  obtain ⟨l,a,r,e,t,q⟩ := h
  obtain ⟨p,r',rfl,d,_⟩ := s.splitAtWall e t.2.2
  exact ⟨_,_,_,rfl,t,by rw [← d.total]; exact q⟩

end TwoRules
