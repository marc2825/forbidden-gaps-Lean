import ForbiddenGaps.PairEscape

/-!
# Reversal and exchange of particles

Reverse the row and complement each particle. This fixes the LR
and RL orientations and preserves both allowance tests independently.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}


/-- Reflect one endpoint. -/
def neg (P : Option Bool) := P.map Bool.not
/-- Reflect one gap. -/
def turn (a : Gap) := g (neg a.right) (neg a.left) a.z
/-- Reflect the entire system. -/
def mirror (w : Row) := (w.map turn).reverse
/-- Two reflections cancel. -/
@[simp] theorem turn_twice (a : Gap) : turn (turn a) = a := by
  rcases a with ⟨_|x,_|y,n⟩ <;> simp [turn,neg]
/-- Reflection reverses concatenation. -/
@[simp] theorem mirror_cat (l r : Row) : mirror (l ++ r) = mirror r ++ mirror l := by
  simp [mirror]
/-- A leading slot becomes a trailing one. -/
@[simp] theorem mirror_head (a : Gap) (w : Row) : mirror (a :: w) = mirror w ++ [turn a] := by
  simp [mirror]
/-- Reflection is an involution on rows. -/
@[simp] theorem mirror_mirror (w : Row) : mirror (mirror w) = w := by
  induction w <;> simp [*,show mirror [] = [] from rfl]
/-- Legality is invariant. -/
@[simp] theorem turn_ok (a : Gap) : ok F (turn a) ↔ ok F a := by
  rcases a with ⟨_|(_|_),_|(_|_),n⟩ <;> rfl
/-- Reflection preserves the constrained orientation. -/
@[simp] theorem turn_bond (a : Gap) : Bond (turn a) ↔ Bond a := by
  rcases a with ⟨_|(_|_),_|(_|_),n⟩ <;> simp [Bond,turn,neg]
/-- Reflection preserves hard gaps at legal entries. -/
theorem turn_hard (h : ok (one A) a) : Hard A (turn a) ↔ Hard A a := by
  rw [hard_iff ((turn_ok a).mpr h),hard_iff h,turn_bond]
  rfl
/-- Legal rows reflect to legal rows. -/
theorem Good.mirror_ok (h : Good F w) : Good F (mirror w) := by
  intro b m
  obtain ⟨a,t,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp m)
  exact (turn_ok a).mpr (h a t)
/-- Both types of move reflect, with the direction of a slide reversed. -/
theorem Step.mirror_step (h : Step f u v) : Step f (mirror u) (mirror v) := by
  induction h with
  | slide l a b r =>
    simp only [mirror_cat,mirror_head,List.append_assoc,List.singleton_append]
    exact .rev (.slide _ (turn b) (turn a) _)
  | flip l P Q x y i j r e t =>
    simp only [mirror_cat,mirror_head,List.append_assoc,List.singleton_append]
    exact .flip _ (neg Q) (neg P) (!y) (!x) j i _ (by cases x <;> cases y <;> simp_all) t
  | rev _ ih => exact ih.rev
/-- Reflect a legal path, including all intermediate vertices. -/
theorem Path.reflect (h : Path F f u v) : Path F f (mirror u) (mirror v) := by
  induction h with
  | stay g => exact .stay g.mirror_ok
  | edge g k t => exact .edge g.mirror_ok k.mirror_ok t.mirror_step
  | join _ _ ih jh => exact ih.join jh

/-- A reflected prefix can be linked to any continuation that meets
the reflected initial particle. -/
theorem Linked.rejoin (h : Linked P w)
    (t : (P = none ∧ r = []) ∨ ∃ x, P = some x ∧ Linked (!x) r) :
    Linked none (mirror w ++ r) := by
  induction h generalizing r with
  | last P n =>
    change Linked none (g none (neg P) n :: r)
    rcases t with ⟨rfl,rfl⟩ | ⟨x,rfl,k⟩
    · exact .last _ _
    · exact .next _ _ _ k
  | next P x n h ih =>
    rw [mirror_head,List.append_assoc,List.singleton_append]
    refine ih (.inr ⟨x,rfl,?_⟩)
    rcases t with ⟨rfl,rfl⟩ | ⟨y,rfl,k⟩
    · exact .last _ _
    · exact .next _ _ _ k

/-- Complete encodings remain complete after reflection. -/
theorem Linked.reflected (h : Linked none w) : Linked none (mirror w) := by
  simpa using h.rejoin (.inl ⟨rfl,rfl⟩)
/-- Mirrored endpoints still agree slot by slot. -/
theorem shape_mirror (e : shape u = shape v) : shape (mirror u) = shape (mirror v) := by
  have h := congrArg (fun w : List (Option Bool × Option Bool) =>
    (w.map fun a => (neg a.2,neg a.1)).reverse) e
  simpa [shape,mirror,turn,List.map_reverse,Function.comp_def] using h

end TwoRules
