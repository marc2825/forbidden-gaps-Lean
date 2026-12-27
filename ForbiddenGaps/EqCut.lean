import ForbiddenGaps.EqLine

/-!
# When the integer path disconnects

With no consecutive allowed loads, the upper threshold is infinite.
The universal quantifier in Short handles that case directly.
-/
namespace EqualEnds
open Bin
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

/-- The condition 0 < q < 2h, including h infinite. -/
def Short (A : Nat → Prop) (q : Nat) := 0 < q ∧ ∀ t, Pair A t → q < 2*t

/-- A missing edge separates all points on opposite sides. -/
theorem Line.cut (s : Line A q i j) (t : ¬ Gate A q k) : i ≤ k ↔ j ≤ k := by
  induction s with
  | stay => exact Iff.rfl
  | edge n _ g =>
    have h : n ≠ k := by intro e; subst n; contradiction
    omega
  | rev _ ih => exact ih.symm
  | join _ _ ih jh => exact ih.trans jh

/-- Under the strict threshold, a middle edge is missing. -/
theorem Short.cut (h : Short A q) : ¬ Line A q 0 q := by
  let m := (q-1)/2
  have pos := h.1
  have t : ¬ Gate A q m := by
    rintro ⟨i,pair,r⟩
    have := h.2 i pair
    unfold m at r
    omega
  intro s
  have := (s.cut t).mp (Nat.zero_le _)
  unfold m at this
  omega

/-- At and above the threshold every edge is traversable. The case q = 0
is included without assuming an allowed pair. -/
theorem toZero (h : ¬ Short A q) (b : i ≤ q) : Line A q i 0 := by
  induction i with
  | zero => exact .stay _ b
  | succ i ih =>
    have gate : Gate A q i := by
      apply Classical.byContradiction
      intro no
      apply h
      exact ⟨by omega,fun t p => by
        have n : ¬ (t ≤ i ∨ i+1+t ≤ q) := fun e => no ⟨t,p,e⟩
        omega⟩
    exact .join (.rev (.edge i b gate)) (ih (by omega))

/-- Disconnection means two legal rows of the same content have no path. -/
def Disconnected (A : Nat → Prop) (p q e : Nat) :=
  ∃ u v, Content p q e u ∧ Content p q e v ∧ Good A u ∧ Good A v ∧ ¬ Route A u v

/-- The exact disconnected range in the four-bin case. -/
theorem four_cut (zero : A 0) : Disconnected A 3 q 1 ↔ Short A q := by
  constructor
  · rintro ⟨u,v,gu,gv,hu,hv,no⟩
    have x : Four A q u := ⟨gu,hu⟩
    have y : Four A q v := ⟨gv,hv⟩
    apply Classical.byContradiction
    intro h
    exact no ((four_iff zero x y).mpr ((toZero h x.bound).join (toZero h y.bound).rev))
  · intro h
    have a := center_ok zero (Nat.zero_le q)
    have b := center_ok zero (Nat.le_refl q)
    exact ⟨_,_,a.1,b.1,a.2,b.2,fun s => h.cut (s.project a)⟩

/-- The tail of the canonical row is legal and empty. -/
theorem emptyFlags (zero : A 0) (l : List Bool) :
    let r := l.map (fun s => (⟨s,0,0⟩ : Bin))
    flags r = l ∧ Good A r ∧ load r = 0 ∧ marks r = 0 := by
  induction l with
  | nil => exact ⟨rfl,good_nil,rfl,rfl⟩
  | cons s l ih =>
    exact ⟨congrArg (List.cons s) ih.1,good_cons.mpr ⟨.inr zero,ih.2.1⟩,
      (Nat.zero_add _).trans ih.2.2.1,(Nat.zero_add _).trans ih.2.2.2⟩

/-- All content is realizable by a mobile row when there is a marker. -/
theorem home_ok (zero : A 0) (pos : 0 < e) (p q : Nat) :
    Content p q e (home p q e) ∧ Mobile A (home p q e) := by
  obtain ⟨f,g,z,x⟩ := emptyFlags zero (shape p).tail
  unfold home
  refine ⟨⟨?_,?_,?_⟩,_,.stay (good_cons.mpr ⟨ok_out _ _ _,g⟩),?_⟩
  · change true :: flags _ = _
    rw [f]
    cases p <;> rfl
  · simp only [load,out,z,Nat.add_zero]
  · simp only [marks,out,x,Nat.add_zero]
  · cases e with
    | zero => contradiction
    | succ e => exact ⟨out q e,List.mem_cons_self,(ok_out _ _ _)⟩

/-- The alternating obstruction is distinct from the mobile component. -/
theorem Budget.disconnect (h : Budget A p q e) (zero : A 0) (pos : 0 < e) :
    Disconnected A p q e := by
  obtain ⟨w,g,t⟩ := h.realize zero
  obtain ⟨f,m⟩ := home_ok zero pos p q
  obtain ⟨_,s,_⟩ := m
  exact ⟨_,_,g,f,t.1,s.ends.1,t.separate (home_ok zero pos p q).2⟩

/-- With one marker and no vacancies there are no residual loads to clear. -/
theorem mobile_empty (m : Mobile A w) (g : Content p 0 1 w) : Route A w (home p 0 1) := by
  obtain ⟨a,r,_,_,s⟩ := m.expose g
  obtain ⟨_,l,x⟩ := s.content g
  simp only [load,marks,mark] at l x
  exact Settles.home ⟨a.mark,r,s,by omega,by omega⟩ g

end EqualEnds
