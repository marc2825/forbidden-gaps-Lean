import ForbiddenGaps.EqFamily

/-!
# An exact finite component at every positive isolated load

Word reachability characterizes every member of the family. A second word exhibits disconnection at the same content.
-/
namespace EqualEnds
open Bin hiding x
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

open NeutralWalk.Letter
variable {U V W L R : Text}

/-- Different isolated loads can protect the two ends of a forbidden
occupied gap in exactly the same way. -/
theorem framed_trapped (l : Iso A p) (r : Iso A q) (bad : ¬ A k) :
    Trapped A (enclosure p q k) := by
  have t : Trapped A [out 0 0] := noMarkers (by simp) rfl
  have u := lockJoin (lockedOne bad) t (c := inn q 0) (.inr r.1) rfl r.rigid
  exact lockJoin t u (c := inn p 0) (.inr l.1) rfl l.rigid

/-- The general asymmetric family gives admissible words of one content. -/
theorem framed_vertex (l : Iso A p) (r : Iso A q) (bad : ¬ A k) (t : i ≤ k) :
    Vertex A 4 (p+k+q) 1 (framed p q k i) := by
  rw [Vertex,counts_iff,legal_code,code_framed p q t]
  exact ⟨⟨rfl,by simp [enclosure,load,out,inn,Nat.add_assoc],rfl⟩,(framed_trapped l r bad).1⟩

/-- Full Proposition 6.7(c). Precisely k+1 positions form the component.
This implication also works if an isolated endpoint load is zero. -/
theorem framed_component (l : Iso A p) (r : Iso A q) (bad : ¬ A k) (t : i ≤ k) :
    Reach A (framed p q k i) W ↔ ∃ j, j ≤ k ∧ W = framed p q k j := by
  rw [reach_code,code_framed p q t]
  have g := framed_trapped l r bad
  constructor
  · intro path
    exact enclosure_read (two_walls l r (g.onlySlides path))
  · rintro ⟨j,y,rfl⟩
    rw [code_framed p q y]
    exact .stay g.1

/-- A positive isolated load gives a trapped row with a single marker
between the two rigid bins. -/
theorem pocket_trapped (h : Iso A n) (pos : 0 < n) : Trapped A (pocket n) := by
  have t : Trapped A [out 0 0] := noMarkers (by simp) rfl
  have bad := h.2.2.resolve_left (Nat.ne_of_gt pos)
  exact bars_trapped h bad 1 t t

/-- All members of the displayed family are admissible with the specified
letter counts. -/
theorem family_vertex (h : Iso A n) (t : i < n) : Vertex A 4 (3*n-1) 1 (family n i) := by
  rw [Vertex,counts_iff,legal_code,code_family t]
  exact ⟨⟨rfl,by simp [pocket,enclosure,load,out,inn]; omega,rfl⟩,(pocket_trapped h (by omega)).1⟩

/-- Proposition 6.3(c). The component of any listed word consists exactly
of the words indexed by 0 through n-1. -/
theorem pocket_component (h : Iso A n) (t : i < n) :
    Reach A (family n i) W ↔ ∃ j, j < n ∧ W = family n j := by
  rw [reach_code,code_family t]
  have pos : 0 < n := by omega
  have g := pocket_trapped h pos
  constructor
  · intro path
    exact pocket_read pos (two_walls h h (g.onlySlides path))
  · rintro ⟨j,y,rfl⟩
    rw [code_family y]
    exact .stay g.1

/-- The comparison word with every vacancy first and its marker last. -/
def outside (n : Nat) : Text := run (3*n-1) ++ [dot,dot,dot,dot,x]

/-- The outside word is a legal vertex of the same content and has a
removable final marker. -/
theorem outside_vertex (zero : A 0) (n : Nat) :
    Vertex A 4 (3*n-1) 1 (outside n) ∧ Free A (code (outside n)) := by
  have z : code (outside n) =
      [out (3*n-1) 0,inn 0 0,inn 0 0,inn 0 0,out 0 1] := by
    simp only [code,outside,run,(read_holes _ _).1,(read_holes _ _).2]
    simp [rest,first,inn,out,mark]
  rw [Vertex,counts_iff,legal_code,z]
  exact ⟨⟨⟨rfl,rfl,rfl⟩,by simp [ok,openBin,inn,out,zero]⟩,
    ⟨out 0 0,by simp [mark,out],ok_out _ _ _⟩⟩

/-- The stated comparison word is not in the n-word component. -/
theorem pocket_outside (zero : A 0) (h : Iso A n) (t : i < n) :
    ¬ Reach A (family n i) (outside n) := by
  rw [reach_code,code_family t]
  obtain ⟨g,m⟩ := outside_vertex zero n
  exact (pocket_trapped h (by omega)).separate ⟨_,.stay ((legal_code _).mp g.2),m⟩

end EqualEnds
