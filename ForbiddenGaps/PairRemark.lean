import ForbiddenGaps.PairDuo

/-!
# The examples after the two-sided proposition

Two failures of the proposed classification without the hypothesis
excluding isolated lengths. The statements use arbitrary target words.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}
variable {α : Type} {X Y Z : List α} {C : Nat → Prop} {xs ys ts ls rs : List Bool}
variable {U V W L R : Word}


/-- Allowed gaps for the first example. -/
def skipOne (k : Nat) := k ≠ 1
/-- Allowed gaps for the second example. -/
def skipTwoFour (k : Nat) := k ≠ 2 ∧ k ≠ 4
/-- The first example has isolated zero. -/
theorem isolated_zero : Isolated skipOne 0 := by unfold Isolated skipOne; decide
/-- The second example has isolated three. -/
theorem isolated_three : Isolated skipTwoFour 3 := by unfold Isolated skipTwoFour; decide

/-- A permutation of one L and one R puts one of them first. -/
theorem sk_pair (p : xs.Perm [false,true]) : ∃ x : Bool, xs = [x,!x] := by
  have e := p.length_eq
  rcases xs with _ | ⟨x,_|⟨y,r⟩⟩ <;> simp at e
  subst r
  have t := p.count_eq true
  exact ⟨x,by cases x <;> cases y <;> simp_all⟩

/-- A legal (1,1,1) word for the first rule has contact and precisely
one exterior vacancy. No other words of that content are missed. -/
theorem first_vertices (p : W.Perm [none,some false,some true]) (g : Legal (both skipOne) W) :
    ∃ x : Bool, W = duoWord x 1 0 0 ∨ W = duoWord x 0 0 1 := by
  obtain ⟨e,h⟩ := stats p
  obtain ⟨x,t⟩ := sk_pair h
  change load (code W) = 1 at e
  have k : Linked none (code W) := scan_link _ _
  have f := (legal_code _).mp g
  suffices ∃ x : Bool, code W = duo x 1 0 0 ∨ code W = duo x 0 0 1 by
    obtain ⟨y,d⟩ := this
    have m (u : Row) (z : code W = u) : W = read u := by rw [← z,code,read_scan]
    exact ⟨y,d.imp (m _) (m _)⟩
  generalize code W = w at e t k f ⊢
  obtain ⟨_|y,i,r,rfl⟩ := k.uncons
  · simp at k; simp [k,sk] at t
  have j := (linked_more.mp k).2
  obtain ⟨_|z,n,r,rfl⟩ := j.uncons
  · simp at j; simp [j,sk] at t
  have l := (linked_more.mp j).2
  obtain ⟨_|a,b,r,rfl⟩ := l.uncons
  · simp at l
    subst r
    change [y,z] = [x,!x] at t
    simp at t
    rcases t with ⟨ty,tz⟩
    subst y z
    have d := duo_good.mp (show Good (both skipOne) (duo x i n b) from f)
    unfold skipOne at d
    simp [load] at e
    exact ⟨x,by simp [duo]; omega⟩
  · change y :: z :: a :: sk r = [x,!x] at t
    simp at t

/-- Both orientations at either exterior split belong to case (ii) but
form only a two-vertex component. -/
theorem first_example (x : Bool) (i j : Nat) (W : Word) :
    Mobile (both skipOne) (code (duoWord x i 0 j)) ∧
      (Reach (both skipOne) (duoWord x i 0 j) W ↔
        W = duoWord x i 0 j ∨ W = duoWord (!x) i 0 j) := by
  refine ⟨duo_low isolated_zero.1 _ _ _,?_⟩
  simp only [duo_component isolated_zero,true_and]
/-- The two words displayed for K = K' = {2,4} have the same case (i)
data and equal content, but are distinct isolated vertices. -/
theorem second_example (W : Word) :
    let U := duoWord false 1 3 0
    let V := duoWord false 0 3 1
    U.Perm V ∧ U ≠ V ∧ Fixed (both skipTwoFour) (code U) (code V) ∧
      (Reach (both skipTwoFour) U W ↔ W = U) ∧
      (Reach (both skipTwoFour) V W ↔ W = V) := by
  refine ⟨?_,by decide,duo_fixed isolated_three (by decide) _ _ _ _ _,
    duo_alone isolated_three (by decide) _ _ _ _,duo_alone isolated_three (by decide) _ _ _ _⟩
  exact (List.perm_middle (a := (none : Option Bool))
    (l₁ := [some false,none,none,none,some true]) (l₂ := [])).symm

end TwoRules
