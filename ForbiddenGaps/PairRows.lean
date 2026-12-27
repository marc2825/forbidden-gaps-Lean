/-!
# Two ordered rules on two particle species

Paper I, Section 6. False denotes L and true denotes R. A gap remembers
its two neighbors. An absent neighbor indicates an exterior gap.
-/
namespace TwoRules

/-- Membership tests for the allowed L-to-R and R-to-L loads. -/
structure Rules where
  lr : Nat → Prop
  rl : Nat → Prop

/-- One gap with its two endpoints and its vacancy load. -/
structure Gap where
  left : Option Bool
  right : Option Bool
  z : Nat
  deriving DecidableEq, Repr

abbrev Row := List Gap
abbrev g := Gap.mk
abbrev mid (p q : Bool) := g (some p) (some q)

namespace Gap
/-- Increase a gap by one. -/
def up (a : Gap) := {a with z := a.z+1}
/-- Change the load only. -/
def put (a : Gap) (k : Nat) := {a with z := k}
/-- Endpoint-specific rule, unconstrained except at a boundary. -/
def allow (F : Rules) (a : Gap) (k : Nat) : Prop :=
  match a.left, a.right with
  | some false, some true => F.lr k
  | some true, some false => F.rl k
  | _, _ => True
/-- Legality of the present load. -/
def ok (F : Rules) (a : Gap) := allow F a a.z
/-- A boundary separates distinct particles. -/
def boundary (a : Gap) := ∃ x y, a.left = some x ∧ a.right = some y ∧ x ≠ y
/-- An unrestricted gap accepts every load. -/
def free (F : Rules) (a : Gap) := ∀ k, allow F a k
/-- A flexible gap can receive or lend a unit. -/
def flex (F : Rules) (a : Gap) := ok F a.up ∨ ∃ b, a = b.up ∧ ok F b
/-- The allowed band at the current load contains zero. -/
def low (F : Rules) (a : Gap) := ∀ k, k ≤ a.z → allow F a k
end Gap

/-- Contact of unlike particles is allowed in both directions. -/
def Contact (F : Rules) := F.lr 0 ∧ F.rl 0
/-- A legal gap is flexible in either direction of the rule. -/
def Fluid (F : Rules) := ∀ a : Gap, a.ok F → a.flex F
/-- Legality of all entries of a row. -/
def Good (F : Rules) (w : Row) := ∀ a ∈ w, a.ok F
/-- Matching successive endpoints, ending with one exterior gap. -/
inductive Linked : Option Bool → Row → Prop where
  | last (P n) : Linked P [g P none n]
  | next (P x n) {r} : Linked (some x) r → Linked P (g P (some x) n :: r)

/-- The total number of vacancies. -/
def load : Row → Nat
  | [] => 0
  | a :: r => a.z + load r
/-- The ordered list of particles. -/
def sk (w : Row) := w.filterMap Gap.right
/-- A raw move. False restricts the graph to slides. -/
inductive Step (f : Bool) : Row → Row → Prop where
  | slide (l : Row) (a b : Gap) (r : Row) :
      Step f (l ++ a :: b.up :: r) (l ++ a.up :: b :: r)
  | flip (l : Row) (P Q : Option Bool) (x y : Bool) (i j : Nat) (r : Row)
      (ne : x ≠ y) (yes : f = true) :
      Step f (l ++ g P x i :: mid x y 0 :: g y Q j :: r)
        (l ++ g P y i :: mid y x 0 :: g x Q j :: r)
  | rev {u v} : Step f u v → Step f v u

/-- A path in the induced graph, including its legal endpoints. -/
inductive Path (F : Rules) (f : Bool) : Row → Row → Prop where
  | stay {u} : Good F u → Path F f u u
  | edge {u v} : Good F u → Good F v → Step f u v → Path F f u v
  | join {u v w} : Path F f u v → Path F f v w → Path F f u w

abbrev Slides (F : Rules) := Path F false
abbrev Route (F : Rules) := Path F true

open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

/-- The empty row is legal. -/
@[simp] theorem good_nil : Good F [] := by simp [Good]
/-- Check the first gap separately. -/
@[simp] theorem good_cons : Good F (a :: w) ↔ a.ok F ∧ Good F w := by simp [Good]
/-- Split a row at an arbitrary position. -/
@[simp] theorem good_cat : Good F (l ++ r) ↔ Good F l ∧ Good F r := by
  constructor
  · exact fun h => ⟨fun a m => h _ (List.mem_append_left _ m),fun a m => h _ (List.mem_append_right _ m)⟩
  · rintro ⟨h,k⟩ a m
    exact (List.mem_append.mp m).elim (h a) (k a)

/-- Vacancy totals add under concatenation. -/
@[simp] theorem load_cat (l r : Row) : load (l ++ r) = load l + load r := by
  induction l <;> simp [load, *,Nat.add_assoc]
/-- Skeletons concatenate. -/
@[simp] theorem sk_cat (l r : Row) : sk (l ++ r) = sk l ++ sk r := by simp [sk]
/-- Altering a load does not alter the allowance function. -/
@[simp] theorem allow_put (F : Rules) (a : Gap) (n k : Nat) :
    allow F (a.put n) k = allow F a k := rfl
/-- Every nonboundary gap is unrestricted. -/
theorem free_of_not (h : ¬ a.boundary) (F : Rules) : a.free F := by
  rcases a with ⟨_|(_|_),_|(_|_),z⟩ <;> simp_all [boundary,free,allow]

/-- Equal neighbors give no restriction. -/
theorem free_same (F : Rules) (x : Bool) (n : Nat) : (mid x x n).free F :=
  free_of_not (by simp [boundary]) F
/-- Free gaps are flexible. -/
theorem Gap.free.flexible (h : a.free F) : a.flex F := .inl (h _)
/-- Free gaps are legal. -/
theorem Gap.free.good (h : a.free F) : a.ok F := h _
/-- All gaps permit zero under the contact hypothesis. -/
theorem Contact.zero (h : Contact F) (a : Gap) : allow F a 0 := by
  rcases a with ⟨_|(_|_),_|(_|_),z⟩ <;> simp_all [Contact,allow]
/-- Legality of a zero gap. -/
theorem Contact.good (h : Contact F) (P Q : Option Bool) : ok F (g P Q 0) :=
  h.zero _

/-- Two slots have the same endpoints and their loads share an allowed band. -/
def Band (F : Rules) (a b : Gap) :=
  a.left = b.left ∧ a.right = b.right ∧
  ∀ k, min a.z b.z ≤ k → k ≤ max a.z b.z → a.allow F k
/-- Pointwise band agreement, including skeleton and endpoint data. -/
inductive Match (F : Rules) : Row → Row → Prop where
  | nil : Match F [] []
  | cons {a b l r} : Band F a b → Match F l r → Match F (a :: l) (b :: r)

end TwoRules
