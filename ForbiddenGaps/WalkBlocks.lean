import ForbiddenGaps.WalkFactors

/-!
# The repeated obstruction, Paper I, Theorem 5.1

A Boolean records which of the two central sites contains the marker.
Successive blocks are separated by two vacancies. The four vertices are
kept as data even when some or all of them agree.
-/
namespace NeutralWalk
universe u
variable {P : Type u}
open Letter
variable {C : Arcs P} {A : Rule P} {a b v w : Word P}

/-- Four vertices with possible repetitions, in walking order. -/
structure Quad (P : Type u) where
  p : P
  q : P
  r : P
  s : P

/-- The three specified arcs exist. Additional arcs are unrestricted. -/
def Follows (C : Arcs P) (d : Quad P) : Prop :=
  C d.p d.q ∧ C d.q d.r ∧ C d.r d.s

/-- The uniform allowed set in the converse excludes exactly one and three. -/
def barrier : Rule P := fun _ _ k => k ≠ 1 ∧ k ≠ 3

/-- The counterexample obeys the contact hypothesis. -/
theorem barrier_zero (C : Arcs P) : Zero C barrier := by
  intro _ _ _
  simp [barrier]

/-- Test for the neutral letter without requiring decidable equality on P. -/
def isX : Letter P → Bool
  | x => true
  | _ => false

/-- The number of neutral letters. -/
def markers (w : Word P) : Nat := w.countP isX

/-- With decidable equality the marker statistic is the ordinary count. -/
theorem markers_count [DecidableEq P] (w : Word P) : markers w = w.count x := by
  induction w with
  | nil => rfl
  | cons t v ih =>
    unfold markers at *
    cases t <;> simp [isX,ih]

/-- First of the two central sites. -/
def mid (i : Bool) : Letter P := if i then o else x

/-- One block in either orientation, with the two rigid gaps of size two. -/
def block (d : Quad P) (i : Bool) : Word P :=
  [atom d.p,o,o,atom d.q,mid i,mid (!i),atom d.r,o,o,atom d.s]

/-- Insert a two-vacancy separator only if another block follows. -/
def sep : List Bool → Word P
  | [] => []
  | _ :: _ => [o,o]

/-- A word encoded by a finite list of block orientations. -/
def train (d : Quad P) : List Bool → Word P
  | [] => []
  | i :: l => block d i ++ (sep l ++ train d l)

/-- Every nonempty train starts with the same particle and two vacancies. -/
theorem begins (d : Quad P) (i : Bool) (l : List Bool) :
    ∃ t, train d (i :: l) = atom d.p :: o :: o :: atom d.q :: t :=
  ⟨_,rfl⟩

/-- A separator never contributes a marker. -/
theorem sep_count (P : Type u) (l : List Bool) : markers (sep (P := P) l) = 0 := by
  cases l <;> rfl

/-- The number of markers is exactly the number of blocks. -/
theorem train_count (d : Quad P) (l : List Bool) : markers (train d l) = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have z := sep_count P l
    have one : markers (block d i) = 1 := by cases i <;> rfl
    unfold markers at *
    simp [train,List.countP_append,one,z,ih,Nat.add_comm]

/-- A nonempty train contains a marker. -/
theorem has_marker (d : Quad P) (i : Bool) (l : List Bool) : x ∈ train d (i :: l) := by
  cases i <;> simp [train,block,mid]

/-- The two internal length-two gaps are allowed. The marker shields the
central length-one gap in either orientation. -/
theorem block_legal (d : Quad P) (i : Bool) (h : Legal C barrier (atom d.s :: b)) :
    Legal C barrier (block d i ++ b) := by
  cases i <;> simp [block,mid,legal_cons,front,lead,barrier] at h ⊢ <;> exact h

/-- Even if the two end species of successive blocks are constrained,
the separator is legal. -/
theorem join_legal (d : Quad P) (l : List Bool) (h : Legal C barrier (train d l)) :
    Legal C barrier (atom d.s :: (sep l ++ train d l)) := by
  cases l with
  | nil => simp [train,sep,legal_cons,front,empty_ok]
  | cons i l =>
    obtain ⟨t,e⟩ := begins d i l
    rw [e] at h ⊢
    refine (legal_cons _ _).mpr ⟨?_,add_left 2 h⟩
    intro p q _ _ _
    change (2 : Nat) ≠ 1 ∧ (2 : Nat) ≠ 3
    decide

/-- All orientation choices give legal words under the uniform rule. -/
theorem train_legal (C : Arcs P) (d : Quad P) (l : List Bool) :
    Legal C barrier (train d l) := by
  induction l with
  | nil => exact empty_ok
  | cons i l ih => exact block_legal d i (join_legal d l ih)

/-- An orientation can be recovered from the first central site. -/
theorem block_unique (d : Quad P) {i j : Bool}
    (eq : block d i ++ a = block d j ++ b) : i = j ∧ a = b := by
  cases i <;> cases j <;> simp [block,mid] at eq ⊢ <;> exact eq

/-- Different lists of orientations encode distinct words of the same
block family, including when the walk repeats a vertex. -/
theorem train_unique (d : Quad P) {l m : List Bool} (eq : train d l = train d m) : l = m := by
  have len : l.length = m.length := by rw [← train_count d,← train_count d,eq]
  induction l generalizing m with
  | nil => cases m <;> simp_all
  | cons i l ih =>
    cases m with
    | nil => simp at len
    | cons j m =>
      obtain ⟨rfl,rest⟩ := block_unique d (i := i) (j := j)
        (a := sep l ++ train d l) (b := sep m ++ train d m) eq
      have e : sep (P := P) l = sep m := by cases l <;> cases m <;> simp_all [sep]
      rw [e] at rest
      exact congrArg (List.cons i) (ih (List.append_cancel_left rest) (by simpa using len))

end NeutralWalk
