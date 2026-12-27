/-!
# Bins between equal letters, Paper I, Section 6

A bin holds z vacancies and x neutral letters. Its Boolean flag records an
outer bin. Rows with arbitrary flags are useful for local path constructions.
Only rows with the prescribed endpoint flags represent whole words.
-/
namespace EqualEnds

/-- One bin before, between or after the copies of the common end letter. -/
structure Bin where
  side : Bool
  z : Nat
  x : Nat
  deriving DecidableEq, Repr

abbrev Row := List Bin

namespace Bin
/-- An inner bin of given loads. -/
def inn (n k : Nat) : Bin := ⟨false,n,k⟩
/-- An outer bin of given loads. -/
def out (n k : Nat) : Bin := ⟨true,n,k⟩
/-- Increment the vacancy load. -/
def up (a : Bin) : Bin := {a with z := a.z+1}
/-- Add a marker. -/
def mark (a : Bin) : Bin := {a with x := a.x+1}
/-- Set the vacancy load while retaining the flag and markers. -/
def put (a : Bin) (n : Nat) : Bin := {a with z := n}
/-- Reset both loads. -/
def blank (a : Bin) : Bin := ⟨a.side,0,0⟩
/-- This bin accepts any number of vacancies. -/
def openBin (a : Bin) : Prop := a.side = true ∨ 0 < a.x
/-- Only an unmarked inner bin is subject to the allowed set. -/
def ok (A : Nat → Prop) (a : Bin) : Prop := a.openBin ∨ A a.z
end Bin
open Bin

/-- Total vacancies. -/
def load : Row → Nat
  | [] => 0
  | a :: r => a.z + load r
/-- Total neutral letters. -/
def marks : Row → Nat
  | [] => 0
  | a :: r => a.x + marks r
/-- Position flags from left to right. -/
def flags (w : Row) := w.map Bin.side
/-- With no particle there is just one bin. -/
def shape : Nat → List Bool
  | 0 => [true]
  | p+1 => true :: (List.replicate p false ++ [true])
/-- Fixed content (p,q,e) and the two outer positions. -/
def Content (p q e : Nat) (w : Row) : Prop :=
  flags w = shape p ∧ load w = q ∧ marks w = e
/-- All bins satisfy their local condition. -/
def Good (A : Nat → Prop) (w : Row) : Prop := ∀ a ∈ w, ok A a

/-- Raw transfers. The Boolean permits marker moves in the full graph
and excludes them in the slide graph. Within-bin exchanges project to equality. -/
inductive Step (f : Bool) : Row → Row → Prop where
  | water (l : Row) (a b : Bin) (r : Row) :
      Step f (l ++ a :: b.up :: r) (l ++ a.up :: b :: r)
  | token (l : Row) (a b : Bin) (r : Row) (yes : f = true) :
      Step f (l ++ a :: b.mark :: r) (l ++ a.mark :: b :: r)
  | rev {u v} : Step f u v → Step f v u

/-- A path with legal endpoints at every transfer. -/
inductive Path (A : Nat → Prop) (f : Bool) : Row → Row → Prop where
  | stay {u} : Good A u → Path A f u u
  | edge {u v} : Good A u → Good A v → Step f u v → Path A f u v
  | join {u v w} : Path A f u v → Path A f v w → Path A f u w

abbrev Slides (A : Nat → Prop) := Path A false
abbrev Route (A : Nat → Prop) := Path A true

variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

/-- Legality splits over a list constructor. -/
@[simp] theorem good_cons : Good A (a :: u) ↔ ok A a ∧ Good A u := by simp [Good]
/-- Legality splits over concatenation. -/
@[simp] theorem good_cat : Good A (u ++ v) ↔ Good A u ∧ Good A v := by
  constructor
  · exact fun h => ⟨fun x m => h _ (List.mem_append_left _ m),fun x m => h _ (List.mem_append_right _ m)⟩
  · rintro ⟨h,k⟩ x m
    exact (List.mem_append.mp m).elim (h x) (k x)
/-- The empty row is legal. -/
@[simp] theorem good_nil : Good A [] := by simp [Good]
/-- Marked bins are always legal. -/
@[simp] theorem ok_mark (A : Nat → Prop) (a : Bin) : ok A a.mark := .inl (.inr (Nat.succ_pos _))
/-- Outer bins are always legal. -/
@[simp] theorem ok_out (A : Nat → Prop) (i j : Nat) : ok A (out i j) := .inl (.inl rfl)
/-- Load is additive. -/
@[simp] theorem load_cat (u v : Row) : load (u ++ v) = load u + load v := by
  induction u <;> simp [load, *,Nat.add_assoc]
/-- Marker count is additive. -/
@[simp] theorem marks_cat (u v : Row) : marks (u ++ v) = marks u + marks v := by
  induction u <;> simp [marks, *,Nat.add_assoc]

/-- The number of bins is one more than the particle count. -/
theorem shape_len (p : Nat) : (shape p).length = p+1 := by cases p <;> simp [shape]
/-- Each step preserves flags and both loads. -/
theorem Step.stats (h : Step f u v) :
    flags u = flags v ∧ load u = load v ∧ marks u = marks v := by
  induction h with
  | rev _ ih => exact ⟨ih.1.symm,ih.2.1.symm,ih.2.2.symm⟩
  | water | token => simp [flags,load,marks,up,mark] <;> omega

/-- A common exterior context preserves the transfer relation. -/
theorem Step.frame (h : Step f u v) (l r : Row) : Step f (l ++ u ++ r) (l ++ v ++ r) := by
  induction h with
  | water s a b t => simpa using Step.water (f := f) (l ++ s) a b (t ++ r)
  | token s a b t yes => simpa using Step.token (l ++ s) a b (t ++ r) yes
  | rev _ ih => exact .rev ih

/-- Both endpoints are legal. -/
theorem Path.ends (h : Path A f u v) : Good A u ∧ Good A v := by
  induction h with
  | stay a => exact ⟨a,a⟩
  | edge a b => exact ⟨a,b⟩
  | join _ _ ih jh => exact ⟨ih.1,jh.2⟩

/-- The full set of statistics stays fixed along a path. -/
theorem Path.stats (h : Path A f u v) :
    flags u = flags v ∧ load u = load v ∧ marks u = marks v := by
  induction h with
  | stay => exact ⟨rfl,rfl,rfl⟩
  | edge _ _ e => exact e.stats
  | join _ _ ih jh => exact ⟨ih.1.trans jh.1,ih.2.1.trans jh.2.1,ih.2.2.trans jh.2.2⟩

/-- A path cannot change the content of the word. -/
theorem Path.content (h : Path A f u v) (hu : Content p q e u) : Content p q e v :=
  ⟨h.stats.1.symm.trans hu.1,h.stats.2.1.symm.trans hu.2.1,h.stats.2.2.symm.trans hu.2.2⟩

/-- Reverse any path. -/
theorem Path.back (h : Path A f u v) : Path A f v u := by
  induction h with
  | stay g => exact .stay g
  | edge a b s => exact .edge b a s.rev
  | join _ _ ih jh => exact .join jh ih

/-- Extend a path by fixed legal rows on either side. -/
theorem Path.frame (h : Path A f u v) (hl : Good A l) (hr : Good A r) :
    Path A f (l ++ u ++ r) (l ++ v ++ r) := by
  induction h with
  | stay g => exact .stay (by simp [g,hl,hr])
  | edge a b s => exact .edge (by simp [a,hl,hr]) (by simp [b,hl,hr]) (s.frame _ _)
  | join _ _ ih jh => exact .join ih jh

/-- Retain a fixed prefix. -/
theorem Path.pre (h : Path A f u v) (hl : Good A l) : Path A f (l ++ u) (l ++ v) := by
  simpa using h.frame hl good_nil
/-- Retain one fixed bin on the left. -/
theorem Path.keep (h : Path A f u v) (ha : ok A a) : Path A f (a :: u) (a :: v) :=
  h.pre (l := [a]) (by simp [ha])
/-- Retain a fixed suffix. -/
theorem Path.post (h : Path A f u v) (hr : Good A r) : Path A f (u ++ r) (v ++ r) :=
  h.frame good_nil hr

/-- Every slide is also permitted in the full graph. -/
theorem Step.full (h : Step false u v) : Step true u v := by
  induction h with
  | water => exact .water _ _ _ _
  | token _ _ _ _ h => contradiction
  | rev _ ih => exact .rev ih
/-- Every slide path is a full path. -/
theorem Path.full (h : Slides A u v) : Route A u v := by
  induction h with
  | stay g => exact .stay g
  | edge a b s => exact .edge a b s.full
  | join _ _ ih jh => exact .join ih jh

end EqualEnds
