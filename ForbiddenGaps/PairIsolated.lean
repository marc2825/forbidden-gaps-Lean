import ForbiddenGaps.PairFillers

/-!
# Two particles at an isolated gap

A general obstruction covering both examples in the two-sided remark.
If both directions use the same allowed set, an isolated gap gives a
singleton component at positive distance and a two-vertex one at contact.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}
variable {α : Type} {X Y Z : List α} {C : Nat → Prop} {xs ys ts ls rs : List Bool}
variable {U V W L R : Word}


/-- Symmetric rules at the two unlike ordered pairs. -/
abbrev both (A : Nat → Prop) : Rules := ⟨A,A⟩
/-- Two unlike particles with three specified loads. -/
def duo (x : Bool) (i n j : Nat) : Row :=
  [g none x i,mid x (!x) n,g (!x) none j]
/-- The corresponding ordinary word. -/
abbrev duoWord (x : Bool) (i n j : Nat) : Word := read (duo x i n j)
/-- The three slots form a complete representation. -/
theorem duo_link (x : Bool) (i n j : Nat) : Linked none (duo x i n j) := by
  simp [duo]
/-- Encoding a two-particle word recovers the three prescribed slots. -/
@[simp] theorem duo_code (x : Bool) (i n j : Nat) :
    code (duoWord x i n j) = duo x i n j := scan_read (duo_link _ _ _ _)
/-- Either orientation has the same central allowance. -/
theorem duo_allowed (x : Bool) (n k : Nat) : allow (both A) (mid x (!x) n) k = A k := by
  cases x <;> rfl
/-- The whole word is legal precisely for an allowed middle load. -/
theorem duo_good : Good (both A) (duo x i n j) ↔ A n := by
  simp [duo,ok,duo_allowed,show ∀ (P : Option Bool) z,
    allow (both A) (g P none z) z from fun P z => (free_of_not (by simp [boundary]) _).good,
    show ∀ (P : Option Bool) z, allow (both A) (g none P z) z from
      fun P z => (free_of_not (by simp [boundary]) _).good]
/-- An isolated middle load cannot move by one. -/
theorem isolated_center (e : Isolated A n) (x : Bool) : ¬ flex (both A) (mid x (!x) n) := by
  rintro (h | ⟨⟨P,Q,m⟩,t,h⟩)
  · exact e.2.1 ((duo_allowed (A := A) x n _).mp h)
  simp [up] at t
  rcases t with ⟨rfl,rfl,rfl⟩
  have d := e.2.2
  simp at d
  exact d ((duo_allowed (A := A) x m m).mp h)
/-- A singleton cannot change by slides. -/
theorem Path.single (p : Slides F [a] w) : w = [a] := by
  have h := p.matching
  cases h with
  | cons t f =>
    cases f
    have e := p.total
    simp [load] at e
    have b := t.1
    have c := t.2.1
    congr 1
    cases a
    simp_all only

/-- Expose a flip in the forward orientation even for a reversed edge. -/
theorem Step.expose (s : Step true u v) :
    Step false u v ∨ ∃ l P Q, ∃ x y : Bool, ∃ i j r, x ≠ y ∧
      u = l ++ g P x i :: mid x y 0 :: g y Q j :: r ∧
      v = l ++ g P y i :: mid y x 0 :: g x Q j :: r := by
  induction s with
  | slide => exact .inl (.slide _ _ _ _)
  | flip _ _ _ _ _ _ _ _ e _ => exact .inr ⟨_,_,_,_,_,_,_,_,e,rfl,rfl⟩
  | rev _ ih =>
    rcases ih with t | ⟨l,P,Q,x,y,i,j,r,e,a,b⟩
    · exact .inl t.rev
    exact .inr ⟨_,_,_,_,_,_,_,_,Ne.symm e,b,a⟩
/-- The only possible nontrivial edge from an isolated middle load
is the reversal of the particles at zero. -/
theorem duo_edge (e : Isolated A n) (s : Step true (duo x i n j) v) (t : Good (both A) v) :
    v = duo x i n j ∨ (n = 0 ∧ v = duo (!x) i n j) := by
  rcases s.expose with d | ⟨l,P,Q,a,b,y,z,r,_,p,q⟩
  · have h : Slides (both A) (duo x i n j) v := .edge (duo_good.mpr e.1) t d
    obtain ⟨l,r,rfl,f,g⟩ := h.splitAtWall (l := [g none x i]) (r := [g (!x) none j]) rfl
      (isolated_center e x)
    rw [f.single,g.single]
    exact .inl rfl
  · have len := congrArg List.length p
    simp [duo] at len
    have c : l = [] := List.length_eq_zero_iff.mp (by omega)
    have d : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst l r
    right
    simp [duo] at p q ⊢
    rcases p with ⟨⟨rfl,rfl,rfl⟩,⟨_,t,rfl⟩,_,rfl,rfl⟩
    simp [q,t]

end TwoRules
