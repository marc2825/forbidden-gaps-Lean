import ForbiddenGaps.EqBound

/-!
# Splitting slide paths at a rigid bin

This argument applies to arbitrary subrows and does not require a
classification of all slide paths.
-/
namespace EqualEnds
open Bin
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

/-- In each orientation a slide replaces two flexible bins and works in
any surrounding context. -/
theorem Step.localPair (s : Step false u v) (g : Good A u) (t : Good A v) :
    ∃ l a b c d r, u = l ++ a :: b :: r ∧ v = l ++ c :: d :: r ∧
      Loose A a ∧ Loose A b ∧ Loose A c ∧ Loose A d ∧
      ∀ x y : Row, Step false (x ++ a :: b :: y) (x ++ c :: d :: y) := by
  induction s with
  | token _ _ _ _ h => contradiction
  | water l a b r =>
    simp only [good_cat,good_cons] at g t
    exact ⟨l,a,b.up,a.up,b,r,rfl,rfl,.inl t.2.1,.inr ⟨b,rfl,t.2.2.1⟩,
      .inr ⟨a,rfl,g.2.1⟩,.inl g.2.2.1,fun _ _ => .water _ _ _ _⟩
  | rev _ ih =>
    obtain ⟨l,a,b,c,d,r,hu,hv,ha,hb,hc,hd,h⟩ := ih t g
    exact ⟨l,c,d,a,b,r,hv,hu,hc,hd,ha,hb,fun x y => (h x y).rev⟩

/-- A single slide leaves the two sides of a rigid bin independent. -/
theorem Step.splitAtWall (s : Step false (l ++ c :: r) v)
    (g : Good A (l ++ c :: r)) (t : Good A v) (rigid : ¬ Loose A c) :
    ∃ x y, v = x ++ c :: y ∧ Slides A l x ∧ Slides A r y := by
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

/-- A whole slide path factors at a rigid bin. -/
theorem Path.splitAtWall (s : Slides A u v) (eq : u = l ++ c :: r) (rigid : ¬ Loose A c) :
    ∃ x y, v = x ++ c :: y ∧ Slides A l x ∧ Slides A r y := by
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

/-- A mark-free legal row is vacuously trapped. -/
theorem noMarkers (g : Good A w) (z : marks w = 0) : Trapped A w := by
  refine ⟨g,?_⟩
  rintro ⟨v,s,b,m,_⟩
  obtain ⟨l,r,rfl,_⟩ := List.eq_append_cons_of_mem m
  have h := s.stats.2.2
  simp [marks,mark,z] at h
  omega

/-- One bin has no internal step in the projected graph. -/
theorem Path.singleton (s : Path A f [a] v) : v = [a] := by
  obtain ⟨h,l,m⟩ := s.stats
  obtain ⟨b,rfl,hb⟩ := List.map_eq_singleton_iff.mp (show v.map Bin.side = [a.side] from h.symm)
  simp [load,marks] at l m
  cases a
  cases b
  simp_all

/-- A marker on a forbidden load in a singleton row cannot be released. -/
theorem lockedOne (h : ¬ A k) : Trapped A [inn k 1] := by
  refine ⟨by simp [show ok A (inn k 1) from ok_mark A (inn k 0)],?_⟩
  rintro ⟨v,s,b,m,g⟩
  rw [s.singleton,List.mem_singleton] at m
  cases b
  simp [mark,inn] at m
  simp_all [ok,openBin]

/-- Inserting a rigid unoccupied bin between trapped rows traps their union. -/
theorem lockJoin (hl : Trapped A l) (hr : Trapped A r) (g : ok A c)
    (x : c.x = 0) (rigid : ¬ Loose A c) : Trapped A (l ++ c :: r) := by
  refine ⟨by simp [g,hl.1,hr.1],?_⟩
  rintro ⟨v,s,b,m,h⟩
  obtain ⟨p,q,rfl,f,t⟩ := s.splitAtWall rfl rigid
  simp only [List.mem_append,List.mem_cons] at m
  rcases m with m | m | m
  · exact (hl.along f).lock ⟨b,m,h⟩
  · subst c
    simp [mark] at x
  · exact (hr.along t).lock ⟨b,m,h⟩

/-- Isolated loads produce exactly the rigid unoccupied bins used here. -/
theorem Iso.rigid (h : Iso A i) : ¬ Loose A (inn i 0) := by
  rintro (u | ⟨⟨s,n,m⟩,eq,g⟩)
  · exact h.2.1 (by simpa [ok,openBin,up,inn] using u)
  simp [inn,up] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  simp [Iso] at h
  exact h.2.2 (by simpa [ok,openBin] using g)

end EqualEnds
