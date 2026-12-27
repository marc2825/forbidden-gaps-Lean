import ForbiddenGaps.PairTransfer

/-!
# Slide classes when neither rule has isolated loads

Normal representatives are unique at fixed total within a band pattern.
Necessity of band agreement does not require flexibility.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

/-- Identical endpoints give identical allowance tests. -/
theorem Band.allow_eq (h : Band F a b) (k : Nat) : a.allow F k = b.allow F k := by
  simp [allow,h.1,h.2.1]

/-- A legal load is in its own band. -/
theorem Band.self (h : ok F a) : Band F a a :=
  ⟨rfl,rfl,fun k l r => by rw [show k = a.z by omega]; exact h⟩
/-- Legal adjacent loads share a band. -/
theorem Band.neighbor (h : ok F a) (t : ok F a.up) : Band F a a.up := by
  refine ⟨rfl,rfl,fun k l r => ?_⟩
  simp only [up] at l r
  rcases (show k = a.z ∨ k = a.z+1 by omega) with rfl | rfl
  · exact h
  · exact t
/-- Band equality is symmetric. -/
theorem Band.symm (h : Band F a b) : Band F b a := by
  refine ⟨h.1.symm,h.2.1.symm,fun k l r => ?_⟩
  rw [← h.allow_eq]
  exact h.2.2 k (by omega) (by omega)
/-- Overlapping intervals compose. -/
theorem Band.trans (h : Band F a b) (t : Band F b c) : Band F a c := by
  refine ⟨h.1.trans t.1,h.2.1.trans t.2.1,fun k l r => ?_⟩
  by_cases x : min a.z b.z ≤ k ∧ k ≤ max a.z b.z
  · exact h.2.2 k x.1 x.2
  rw [h.allow_eq]
  exact t.2.2 k (by omega) (by omega)
/-- A minimum of a band is no larger than any other load in it. -/
theorem Band.le (h : Band F a b) (t : Bottom F a) : a.z ≤ b.z := by
  apply Nat.le_of_not_gt
  intro y
  apply t
  refine ⟨a.put (a.z-1),?_,h.2.2 (a.z-1) (by omega) (by omega)⟩
  cases a
  simp [up,put] at *
  omega

/-- Two minima in the same band coincide as gaps. -/
theorem Band.unique (h : Band F a b) (t : Bottom F a) (s : Bottom F b) : a = b := by
  have z := Nat.le_antisymm (h.le t) (h.symm.le s)
  obtain ⟨p,q,_⟩ := h
  cases a; cases b; simp_all

/-- A legal row matches itself. -/
theorem Match.self (h : Good F w) : Match F w w := by
  induction w with
  | nil => exact .nil
  | cons a l ih => exact .cons (.self (good_cons.mp h).1) (ih (good_cons.mp h).2)
/-- Exchange the rows of a match. -/
theorem Match.symm (h : Match F u v) : Match F v u := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons a.symm ih
/-- Compose matching band patterns. -/
theorem Match.trans (h : Match F u v) (k : Match F v w) : Match F u w := by
  induction h generalizing w with
  | nil => exact k
  | cons a _ ih => cases k with | cons b t => exact .cons (a.trans b) (ih t)
/-- Concatenate matching patterns. -/
theorem Match.cat (h : Match F u v) (k : Match F l r) : Match F (u ++ l) (v ++ r) := by
  induction h with
  | nil => exact k
  | cons a _ ih => exact .cons a ih
/-- A slide step never changes a band. -/
theorem Step.matching (h : Step false u v) (g : Good F u) (t : Good F v) : Match F u v := by
  induction h with
  | rev _ ih => exact (ih t g).symm
  | flip _ _ _ _ _ _ _ _ _ e => contradiction
  | slide l a b r =>
    simp only [good_cat,good_cons] at g t
    exact (Match.self g.1).cat (.cons (.neighbor g.2.1 t.2.1)
      (.cons (Band.neighbor t.2.2.1 g.2.2.1).symm (.self g.2.2.2)))
/-- Slide paths preserve every band. -/
theorem Path.matching (h : Slides F u v) : Match F u v := by
  induction h with
  | stay g => exact .self g
  | edge a b s => exact s.matching a b
  | join _ _ ih jh => exact ih.trans jh
/-- A band match fixes the whole skeleton. -/
theorem Match.sk_eq (h : Match F u v) : sk u = sk v := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [sk,List.filterMap_cons,a.2.1] at *; rw [ih]

/-- Matching rows at their band minima agree entry by entry. -/
theorem Match.fixed (h : Match F u v) (g : ∀ a ∈ u, Bottom F a)
    (t : ∀ b ∈ v, Bottom F b) : u = v := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.forall_mem_cons] at g t
    rw [a.unique g.1 t.1,ih g.2 t.2]

/-- The first load is determined by the total after all other minima
are fixed. -/
theorem Match.normal_eq (h : Match F u v) (g : Normal F u) (t : Normal F v)
    (e : load u = load v) : u = v := by
  cases h with
  | nil => rfl
  | @cons a b l r k m =>
    have z := m.fixed g t
    subst r
    have y : a.z = b.z := by simpa [load] using e
    obtain ⟨p,q,_⟩ := k
    cases a; cases b; simp_all

/-- The common band pattern and total suffice for slides when each legal
gap is flexible. -/
theorem slides_of_match (fluid : Fluid F) (g : Good F u) (t : Good F v)
    (a : Linked none u) (b : Linked none v) (m : Match F u v) (z : load u = load v) :
    Slides F u v := by
  obtain ⟨x,h,p⟩ := optimize g a false
  obtain ⟨y,k,q⟩ := optimize t b false
  have e := (h.matching.symm.trans (m.trans k.matching)).normal_eq
    (p.normal fluid) (q.normal fluid) (h.total.symm.trans (z.trans k.total))
  subst y
  exact h.join k.back

end TwoRules
