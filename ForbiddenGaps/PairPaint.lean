import ForbiddenGaps.PairAdjacent

/-!
# Words with two filler letters

The projection erases the distinction between the two fillers. The
color list retains the fillers alone, in their original order.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}
variable {U V W L R : Word} {xs ys ls rs : List Bool}


/-- Particle species and the two filler letters. True as a filler denotes o'. -/
inductive Tile where
  | particle (x : Bool)
  | fill (x : Bool)
  deriving DecidableEq, Repr

abbrev Painted := List Tile
open Tile
variable {X Y Z H T : Painted} {a₁ a₂ : Tile}

/-- Replace both fillers by one symbol. -/
def forget : Tile → Option Bool
  | particle x => some x
  | fill _ => none
/-- Keep only filler colors. -/
def color : Tile → Option Bool
  | particle _ => none
  | fill x => some x
/-- The projection of Proposition 6.8. -/
def erase (X : Painted) := X.map forget
/-- The ordered color sequence of all fillers. -/
def colors (X : Painted) := X.filterMap color
/-- The literal four-letter avoidance condition. -/
def Avoid (A : Nat → Prop) (X : Painted) :=
  ∀ W : List Bool, (particle false :: (W.map fill ++ [particle true])) <:+: X → A W.length
/-- A projected vacancy sequence consists precisely of fillers. -/
theorem erased_run (e : erase X = holes n) :
    ∃ W : List Bool, X = W.map fill ∧ W.length = n := by
  induction n generalizing X with
  | zero => simp [erase,holes] at e; exact ⟨[],e,rfl⟩
  | succ n ih =>
    rw [holes,List.replicate_succ] at e
    obtain ⟨a,r,rfl,t,d⟩ := List.map_eq_cons_iff.mp e
    obtain ⟨W,rfl,h⟩ := ih d
    cases a with
    | particle => contradiction
    | fill x => exact ⟨x :: W,rfl,by simp [h]⟩

/-- A visible particle has a unique lift. -/
theorem particle_of (e : forget a₁ = some x) : a₁ = particle x := by
  cases a₁ <;> simp_all [forget]
/-- A projected vacancy carries exactly one color. -/
theorem filler_of (e : forget a₁ = none) : ∃ x, a₁ = fill x := by
  cases a₁ <;> simp_all [forget]
/-- A projected forbidden factor lifts to a factor with arbitrary colors. -/
theorem lift_factor (h : (some false :: (holes n ++ [some true])) <:+: erase X) :
    ∃ W : List Bool, (particle false :: (W.map fill ++ [particle true])) <:+: X ∧ W.length = n := by
  obtain ⟨l,r,e⟩ := h
  rw [List.append_assoc] at e
  obtain ⟨H,S,rfl,_,t⟩ := List.map_eq_append_iff.mp e.symm
  obtain ⟨a,u,rfl,d,f⟩ := List.map_eq_cons_iff.mp t
  change u.map forget = (holes n ++ [some true]) ++ r at f
  rw [List.append_assoc] at f
  obtain ⟨T,V,rfl,g,q⟩ := List.map_eq_append_iff.mp f
  obtain ⟨b,Z,rfl,h,_⟩ := List.map_eq_cons_iff.mp q
  obtain ⟨W,rfl,p⟩ := erased_run g
  exact ⟨W,⟨H,Z,by simp [particle_of d,particle_of h]⟩,p⟩
/-- Erasing the colors of any run yields exactly its length in vacancies. -/
theorem erase_fill (xs : List Bool) : (xs.map fill).map forget = holes xs.length := by
  induction xs <;> simp [forget,holes,List.replicate_succ, *]

/-- The literal word restriction is exactly the graph restriction of
the projected word, without any condition on the two colors. -/
theorem avoid_iff : Avoid A X ↔ Legal (one A) (erase X) := by
  constructor
  · intro f x y n t
    cases x <;> cases y
    · trivial
    · obtain ⟨W,e,rfl⟩ := lift_factor t
      exact f W e
    · trivial
    · trivial
  · rintro h W ⟨l,r,e⟩
    apply h false true W.length
    refine ⟨erase l,erase r,?_⟩
    rw [← e]
    simp only [erase,List.map_append,List.map_cons,List.map_nil,erase_fill,forget]

/-- The color count equals the vacancy count of the projected word. -/
theorem length_colors (X : Painted) : (colors X).length = (erase X).count none := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    unfold colors erase at *
    cases a <;> simp [color,forget,ih]
/-- A projected word and its ordered colors uniquely specify the word. -/
theorem recover (p : erase X = erase Y) (d : colors X = colors Y) : X = Y := by
  induction X generalizing Y with
  | nil => simpa [erase] using p
  | cons a X ih =>
    cases Y with
    | nil => simp [erase] at p
    | cons b Y =>
      simp only [erase,List.map_cons,List.cons.injEq] at p
      cases a <;> cases b <;> simp [forget] at p <;> simp [colors,color] at d
      · rw [p.1,ih p.2 d]
      · rw [d.1,ih p d.2]

end TwoRules
