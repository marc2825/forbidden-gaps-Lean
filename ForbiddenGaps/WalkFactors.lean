import ForbiddenGaps.WalkGraph

/-!
# Reading constrained gaps in the presence of a marker

The first non-vacancy can be a marker, in which case no bond crosses it.
All criteria below are derived from the forbidden-factor definition.
-/
namespace NeutralWalk
universe u
variable {P : Type u}
open Letter
variable {C : Arcs P} {A : Rule P} {a b v w : Word P}

/-- Number of initial vacancies. -/
def lead : Word P → Nat
  | o :: v => lead v + 1
  | _ => 0

/-- First particle, stopping at a marker or the end. -/
def front : Word P → Option P
  | atom q :: _ => some q
  | o :: v => front v
  | _ => none

/-- The two statistics identify the initial vacancy run and particle. -/
theorem entry (q : P) (k : Nat) (v : Word P) :
    holes k ++ [atom q] <+: v ↔ front v = some q ∧ lead v = k := by
  induction k generalizing v with
  | zero =>
    cases v with
    | nil => simp [front]
    | cons t v => cases t <;> simp [List.cons_prefix_cons,front,lead,eq_comm]
  | succ k ih =>
    cases v with
    | nil => simp [holes,List.replicate_succ,front]
    | cons t v =>
      unfold holes at *
      cases t <;> simp [List.replicate_succ,List.cons_prefix_cons,front,lead,ih]

/-- A new first letter adds at most one bond to the suffix. -/
theorem legal_cons (t : Letter P) (v : Word P) :
    Legal C A (t :: v) ↔
    (∀ p q, atom p = t → C p q → front v = some q → A p q (lead v)) ∧ Legal C A v := by
  unfold Legal
  simp only [List.infix_cons_iff,factor,List.cons_prefix_cons,entry]
  constructor
  · intro h
    exact ⟨fun p q e c f => h p q _ c (.inl ⟨e,f,rfl⟩),
      fun p q k c u => h p q k c (.inr u)⟩
  · rintro ⟨g,h⟩ p q k c (⟨e,f,rfl⟩ | u)
    · exact g p q e c f
    · exact h p q k c u

/-- The empty word has no bond. -/
theorem empty_ok : Legal C A [] := by
  rintro p q k _ ⟨a,b,e⟩
  have := congrArg List.length e
  simp [factor] at this

/-- Deleting the first letter preserves legality. -/
theorem Legal.tail {t : Letter P} (h : Legal C A (t :: v)) : Legal C A v :=
  ((legal_cons t v).mp h).2

/-- A prefix of a legal word is legal. -/
theorem Legal.left (h : Legal C A (a ++ b)) : Legal C A a := by
  rintro p q k c ⟨u,v,e⟩
  exact h p q k c ⟨u,v ++ b,by rw [← List.append_assoc,e]⟩

/-- A suffix of a legal word is legal. -/
theorem Legal.right (h : Legal C A (a ++ b)) : Legal C A b := by
  induction a with
  | nil => exact h
  | cons _ _ ih => exact ih h.tail

/-- A marker ends the initial gap in exactly the same way as the end of a word. -/
theorem front_cut (a b : Word P) :
    front (a ++ x :: b) = front a ∧ lead (a ++ x :: b) = lead a := by
  induction a with
  | nil => exact ⟨rfl,rfl⟩
  | cons t a ih => cases t <;> simp [lead,front,ih.1,ih.2]

/-- A marker separates legality on its left and right. -/
theorem cut (a b : Word P) : Legal C A (a ++ x :: b) ↔ Legal C A a ∧ Legal C A b := by
  induction a with
  | nil => simp [legal_cons,empty_ok]
  | cons t a ih =>
    rw [List.cons_append,legal_cons,ih,legal_cons,(front_cut a b).1,(front_cut a b).2,and_assoc]

/-- Paths on the right of a marker keep any legal prefix. -/
theorem Path.onRight (h : Path C A v w) (ha : Legal C A a) :
    Path C A (a ++ x :: v) (a ++ x :: w) := by
  have s (y : Word P) (hy : Legal C A y) : Legal C A ((a ++ [x]) ++ y ++ []) := by
    simpa using (cut (C := C) (A := A) a y).mpr ⟨ha,hy⟩
  simpa using h.frame (a ++ [x]) [] s

/-- Paths on the left of a marker keep any legal suffix. -/
theorem Path.onLeft (h : Path C A v w) (hb : Legal C A b) :
    Path C A (v ++ x :: b) (w ++ x :: b) :=
  h.frame [] (x :: b) (fun y hy => (cut y b).mpr ⟨hy,hb⟩)

/-- A prefix whose particles have no outgoing arcs adds no constraint. -/
theorem prefix_free (h : Legal C A b) (safe : ∀ p q, atom p ∈ a → ¬ C p q) :
    Legal C A (a ++ b) := by
  induction a with
  | nil => exact h
  | cons t a ih =>
    exact (legal_cons _ _).mpr ⟨fun p q e c _ => False.elim (safe p q (by simp [e]) c),
      ih fun p q m => safe p q (.tail t m)⟩

/-- The first exposed particle after concatenation is either unchanged
with its original gap or belongs to the appended word. -/
theorem front_append {q : P} (h : front (a ++ b) = some q) :
    (front a = some q ∧ lead (a ++ b) = lead a) ∨ atom q ∈ b := by
  induction a with
  | nil =>
    right
    obtain ⟨v,e⟩ := (entry q (lead b) b).mpr ⟨h,rfl⟩
    rw [← e]
    simp
  | cons t a ih =>
    cases t with
    | atom r => exact .inl ⟨h,rfl⟩
    | x => contradiction
    | o =>
      rcases ih h with ⟨e,z⟩ | m
      · exact .inl ⟨e,congrArg Nat.succ z⟩
      · exact .inr m

/-- A suffix whose particles have no incoming arcs adds no constraint. -/
theorem suffix_free (h : Legal C A a) (safe : ∀ p q, atom q ∈ b → ¬ C p q) :
    Legal C A (a ++ b) := by
  induction a with
  | nil =>
    induction b with
    | nil => exact empty_ok
    | cons t b ih =>
      refine (legal_cons _ _).mpr ⟨?_,ih fun p q m => safe p q (.tail t m)⟩
      intro p q _ c f
      obtain ⟨v,e⟩ := (entry q (lead b) b).mpr ⟨f,rfl⟩
      have m : atom q ∈ b := by rw [← e]; simp
      exact False.elim (safe p q (.tail t m) c)
  | cons t a ih =>
    refine (legal_cons _ _).mpr ⟨?_,ih h.tail⟩
    intro p q e c f
    rcases front_append (a := a) (b := b) f with ⟨u,z⟩ | m
    · change A p q (lead (a ++ b))
      rw [z]
      exact ((legal_cons _ _).mp h).1 p q e c u
    · exact False.elim (safe p q m c)

/-- Initial vacancies impose no constraint. -/
theorem add_left (k : Nat) (h : Legal C A b) : Legal C A (holes k ++ b) :=
  prefix_free h (by simp [holes])

/-- Final vacancies impose no constraint. -/
theorem add_right (k : Nat) (h : Legal C A a) : Legal C A (a ++ holes k) :=
  suffix_free h (by simp [holes])

/-- If contact is allowed, all words without vacancies are legal. -/
theorem packed (z : Zero C A) (h : o ∉ w) : Legal C A w := by
  rintro p q k c ⟨a,b,e⟩
  cases k with
  | zero => exact z p q c
  | succ k =>
    rw [← e] at h
    exact False.elim (h (by simp [factor,holes,List.replicate_succ]))

end NeutralWalk
